"""Audit the published inventory, replay report, and integer CZ separator."""

import hashlib
import json
import math
import os
import re
from collections import defaultdict
from functools import lru_cache
from pathlib import Path


ROOT = Path(__file__).resolve().parent
TICKS = 10**14
DEN = 10**18
BUDGET = 4 * 10**20


def require(condition, message):
    if not condition:
        raise ValueError(message)


def inventory():
    files = {}
    modules = set()
    declarations = []
    forbidden = re.compile(r'\b(?:sorry|sorryAx|admit|native_decide|nativeDecide|axiom|unsafe|extern|implemented_by|run_tac|ofReduceBool|ofReduceNat)\b|import Mathlib(?:\.Tactic)?\s*$', re.M)
    for directory, folders, names in os.walk(ROOT, followlinks=False):
        base = Path(directory)
        if base == ROOT:
            folders[:] = [name for name in folders if name not in ('.git', '.lake')]
        for folder in folders:
            require(not (base / folder).is_symlink(), 'directory link')
        for name in names:
            path = base / name
            rel = path.relative_to(ROOT).as_posix()
            if rel in ('.git', 'trace/verification.jsonl'):
                continue
            require(not path.is_symlink() and path.is_file(), rel)
            if rel != 'SHA256SUMS':
                files[rel] = hashlib.sha256(path.read_bytes()).hexdigest()
            if path.suffix == '.lean':
                source = path.read_text('utf8')
                require(not forbidden.search(source), rel)
                modules.add(rel[:-5].replace('/', '.'))
                namespace = []
                for line in source.splitlines():
                    if line.startswith('namespace '):
                        namespace.append(line.split()[1])
                    if line.startswith('end '):
                        require(namespace.pop() == line.split()[1], rel)
                    match = re.match(r'^(?:@\[simp\] )?theorem (\S+)', line)
                    if match:
                        declarations.append('.'.join(namespace + [match[1]]))
    expected = sorted(f'{digest}  {name}' for name, digest in files.items())
    require(sorted((ROOT / 'SHA256SUMS').read_text('utf8').splitlines()) == expected, 'inventory mismatch')
    output = (ROOT / 'lean_verification_output.txt').read_text('utf8')
    header, sep, replay = output.partition('$ lake env leanchecker --verbose P101\n')
    require(sep and 'Build completed successfully' in header and 'lake build exit 0' in header
            and 'lean exit 0' in header and 'warning:' not in output and 'error:' not in output, 'build')
    lines = replay.splitlines()
    require(lines[-1] == 'leanchecker exit 0' and sorted(lines[:-1]) ==
            sorted('replaying ' + name for name in modules), 'module coverage')
    targets = re.findall(r'^#print axioms (\S+)', (ROOT / 'P101.lean').read_text('utf8'), re.M)
    names = [name if name.startswith('P101.') else 'P101.' + name for name in targets]
    require(len(modules) == 87 and len(names) == 2086 and sorted(names) == sorted(declarations),
            'source theorem inventory')
    reports = re.findall(r"^'([^']+)' (.+)$", header, re.M)
    require([name for name, _ in reports] == names and 'P101.Gate.time_gt' in names, 'axiom report coverage')
    for name, report in reports:
        if report == 'does not depend on any axioms':
            continue
        match = re.fullmatch(r'depends on axioms: \[(.*)\]', report)
        require(match and set(match[1].split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}, name)
    print(f'{len(files)} file hashes, {len(modules)} replayed modules, {len(names)} axiom reports')


def bar(word):
    return tuple(index ^ 4 for index in word)


@lru_cache(None)
def reduce_word(word):
    for ground in (0, 1):
        if ground in word and ground + 4 in word:
            rest = list(word)
            rest.remove(ground)
            rest.remove(ground + 4)
            tail = tuple(rest)
            return reduce_word(tail) + tuple((key, -sign) for key, sign in
                                            reduce_word((ground + 2, ground + 6) + tail))
    return ((min(tuple(sorted(word)), tuple(sorted(bar(word)))), 1),)


def add(poly, word, value):
    for key, sign in reduce_word(word):
        poly[key] += sign * value


def literals(source, kind):
    entries = [json.loads(entry) for entry in re.findall(kind + r'% "([^"\n]+)"', source)]
    def integers(item):
        return type(item) is int or (type(item) is list and all(map(integers, item)))
    require(integers(entries), 'non-integer literal')
    return entries


def read(name):
    return (ROOT / 'P101' / (name + '.lean')).read_text('utf8')


def check_nodes():
    data = read('CertificateData')
    words = list(map(tuple, literals(data, 'wordVec')[0]))
    rows = literals(data, 'intVec')
    require(len(words) == 23 and len(rows) == 181 and all(len(row) == 23 for row in rows), 'storage')
    for word, final in zip(words, rows[-1]):
        require(all(0 <= index < 8 for index in word), 'coordinate')
        signs = [1 if index < 4 else -1 for index in word]
        require(sum(sign * (1 + index % 2) for index, sign in zip(word, signs)) == 0, 'sector phase')
        require(sum(sign for index, sign in zip(word, signs) if index % 4 >= 2) == 0, 'drive phase')
        require(not final or sum(index % 2 for index in word) % 2 == 1, 'terminal sign')
    initial = sum(value for word, value in zip(words, rows[0]) if all(index % 4 < 2 for index in word))
    require(initial == 2889782554714926219264 and 5 * initial > 19 * BUDGET, 'margin')
    bases = [list(map(tuple, literals(read(f'Plan{slot}'), 'wordVec')[0])) for slot in range(6)]
    cells = re.findall(r'theorem interval(\d+) : Mesh \(knot (\d+)\) \(knot (\d+)\)', read('Conclusion'))
    require(len(cells) == 60, 'mesh size')
    root = math.isqrt(2 * DEN**2)
    tick = 0
    for piece, (number, start, end) in enumerate(cells):
        require(int(number) == piece and int(start) == tick < int(end), 'mesh order')
        width = int(end) - tick
        tick = int(end)
        if piece % 2 == 0:
            tables = literals(read(f'Gram/G{4 * piece}'), 'intRows')
            require(len(tables) == 48, 'Gram packet')
        for node in range(4):
            offset = 6 * (4 * (piece % 2) + node)
            base = defaultdict(int)
            for basis, matrix in zip(bases, tables[offset:offset+6]):
                require(len(basis) == len(matrix) and len(set(map(len, matrix))) == 1, 'Gram dimensions')
                for left, vec in zip(basis, matrix):
                    for right, other in zip(basis, matrix):
                        dot = sum(first * second for first, second in zip(vec, other))
                        add(base, bar(left) + right, -DEN * width * dot)
            index = 3 * piece + node
            radical = defaultdict(int)
            for column, word in enumerate(words):
                value = rows[index][column]
                change = node * (value - rows[index-1][column]) if node else 0
                if node < 3:
                    change += (3-node) * (rows[index+1][column] - value)
                add(base, word, 2 * DEN * TICKS * change)
                for pos, coord in enumerate(word):
                    shifted = word[:pos] + (coord ^ 2,) + word[pos+1:]
                    coeff = width * value * (1 if coord % 4 >= 2 else -1)
                    if coord % 2:
                        add(radical, shifted, coeff)
                    else:
                        add(base, shifted, DEN * coeff)
            for num in (root, root + 1):
                mass = sum(abs(base[key] + num * radical[key]) for key in base.keys() | radical.keys())
                require(mass <= 2 * DEN * width * BUDGET, f'residual {piece}:{node}')
    require(5 * tick == 19 * TICKS, 'half horizon')
    print('240 Bernstein nodes, 1440 Gram blocks, 480 rational endpoint inequalities')
    print(f'Half-time separation: {initial - 19 * BUDGET // 5}/10^24 > 0')


if __name__ == '__main__':
    inventory()
    check_nodes()
