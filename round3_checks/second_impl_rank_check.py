#!/usr/bin/env python3
"""Check the recorded rational rank witnesses using a second implementation.

Build complete finite block-diagonal layer matrices, multiply all 16 columns
jointly, and evaluate selected minors with SymPy's domain-ge determinant.
No function from the producing checker or the frozen verifier is imported.
Default is read-only; --output explicitly writes a separate JSON receipt.

Copyright 2026 Matthew Protti. Licensed under the Apache License, Version 2.0.
"""
from pathlib import Path
import argparse
import ast
import hashlib
import json
from math import gcd
import time

import sympy as s


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', nargs='?', type=Path,
                        default=Path(__file__).resolve().parent.parent)
    parser.add_argument('--receipt', type=Path, help='Override the produced rank certificate')
    parser.add_argument('--output', type=Path, help='Optional second-implementation JSON receipt')
    args = parser.parse_args()
    started = time.perf_counter()
    root = args.root.resolve()
    receipt = args.receipt or root/'round3_checks/finite_time_ranks.json'
    witness = json.loads(receipt.read_text())
    manifest = dict(line.split('  ', 1)[::-1]
                    for line in (root/'frozen/SHA256SUMS').read_text().splitlines())
    source_hashes = {}
    for name, relative in [('six.json', 'data/six.json'), ('p5.json', 'data/p5.json'),
                           ('universal.py', 'src/universal.py')]:
        source_hashes[relative] = digest(root/'frozen'/relative)
        require(source_hashes[relative] == witness['source_hashes'][name] == manifest[relative],
                'selected frozen source and manifest binding: '+relative)
    tree = ast.parse((root/'frozen/src/universal.py').read_text())
    literal = next(ast.literal_eval(node.value) for node in tree.body
                   if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
                   and node.targets[0].id == 'M')
    require(literal == witness['rational_family']['M'], 'literal M in the certificate')
    M = s.Matrix(literal)
    J2 = s.Matrix([[0, 1], [-1, 0]])
    J8 = s.diag(J2, J2, J2, J2)
    require(M.T*J8*M == 400*J8, 'integer symplectic identity')
    require(witness['rational_family']['integer_propagation_denominator_value'] == 20**8,
            'eight-layer denominator')
    require(witness['width'] == 4 and witness['coordinates_per_site'] == 4
            and witness['output_generators'] == 16, 'four-site label dimensions')

    # Sites -10,...,15 contain every eight-layer cone from output starts 0,1.
    # The unmatched boundary sites in odd layers stay zero. Identity blocks
    # there therefore have no effect on any propagated column.
    first_site, last_site = -10, 15
    layer_even = s.diag(*([M]*13))
    layer_odd = s.diag(s.eye(4), *([M]*12), s.eye(4))
    require(layer_even.shape == layer_odd.shape == (104, 104), 'finite layer dimensions')
    records = witness['rational_family']['records']
    require([r['output_start'] for r in records] == [0, 1], 'both output alignments')
    verified = []
    total_minors = 0
    for record in records:
        output_start = record['output_start']
        require(record['periods'] == 4 and record['layers'] == 8
                and record['output_start_parity'] == output_start % 2, 'time and parity')
        propagation = s.zeros(104, 16)
        propagation[4*(output_start-first_site):4*(output_start-first_site)+16, :] = s.eye(16)
        for step in range(8):
            require(propagation[:4, :] == s.zeros(4, 16)
                    and propagation[-4:, :] == s.zeros(4, 16), 'unused causal padding')
            propagation = (layer_odd if step % 2 == 0 else layer_even)*propagation
        support = [site for site in range(first_site, last_site+1)
                   if any(propagation[4*(site-first_site):4*(site-first_site)+4, :])]
        require(support == record['propagated_support'], 'independent support range')
        starts = list(range(min(support)-3, max(support)+1))
        require([w['input_start'] for w in record['windows']] == starts,
                'complete list of intersecting input intervals')
        require(record['intervals_tested'] == len(starts), 'interval count')
        for window in record['windows']:
            input_start = window['input_start']
            require(window['input_start_parity'] == input_start % 2, 'input parity')
            determinants = []
            coefficients = []
            for minor in window['maximal_minors']:
                rows = minor['rows']
                require(len(rows) == 16 and len({tuple(row) for row in rows}) == 16,
                        'sixteen distinct rows')
                require(all(first_site <= site <= last_site and 0 <= coord < 4
                            and not input_start <= site <= input_start+3 for site, coord in rows),
                        'selected rows are exterior coordinates')
                indices = [4*(site-first_site)+coord for site, coord in rows]
                selected = propagation.extract(indices, list(range(16)))
                value = int(selected.det(method='domain-ge'))
                require(value == int(minor['determinant']), 'independent signed determinant')
                determinants.append(value)
                coefficients.append(int(minor['bezout_coefficient']))
            divisor = gcd(*determinants)
            exponents = window['gcd_prime_exponents']
            require(set(exponents) == {'2', '3', '5'} and all(v >= 0 for v in exponents.values()),
                    'allowed prime factors')
            require(divisor > 0 and divisor == int(window['gcd_of_recorded_minors'])
                    == 2**exponents['2']*3**exponents['3']*5**exponents['5'],
                    'independent gcd and prime-power equality')
            require(sum(c*d for c, d in zip(coefficients, determinants)) == divisor,
                    'independent Bezout equality')
            verified.append({'output_start': output_start, 'input_start': input_start,
                             'maximal_minors_verified': len(determinants),
                             'gcd_prime_exponents': exponents, 'bezout_verified': True})
            total_minors += len(determinants)
    require(len(verified) == 44 and total_minors == 94, 'expected certificate inventory')
    result = {'status': 'PASS', 'sympy_version': s.__version__,
              'method': '104x104 block-diagonal layer matrices jointly multiply all 16 columns; SymPy domain-ge exact determinants; no producing-checker or frozen-verifier imports.',
              'input_receipt_sha256': digest(receipt), 'selected_source_hashes': source_hashes,
              'literal_M_matches': True, 'integer_symplectic_identity': True,
              'periods': 4, 'layers': 8, 'denominator': 20**8,
              'padding_sites': [first_site, last_site], 'unused_padding_verified': True,
              'relative_intervals_verified': len(verified), 'signed_integer_minors_verified': total_minors,
              'bezout_identities_verified': len(verified), 'records': verified,
              'scope': 'Full exterior rank at t=4 for every prime p>=7. This does not by itself establish later times or classification completeness.',
              'elapsed_seconds': time.perf_counter()-started}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    print('PASS: selected frozen source hashes and literal M match.')
    print('PASS: second block-matrix propagation agrees on both causal supports and all 44 intervals.')
    print('PASS: all 94 signed integer determinants agree using SymPy domain-ge.')
    print('PASS: all 44 gcd factorizations and integer Bezout identities agree.')
    print('Elapsed seconds:', result['elapsed_seconds'])


if __name__ == '__main__':
    main()
