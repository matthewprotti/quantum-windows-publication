#!/usr/bin/env python3
"""Direct physical-window ranks at t=3,4; imports no supplied verifier.

An optional JSON receipt includes a nonzero maximal minor for every t=4
exterior matrix. For the rational family, a gcd of integer maximal minors with
no prime divisors above 5 certifies full rank in every characteristic p >= 7.

Copyright 2026 Matthew Protti. Licensed under Apache License, Version 2.0.
"""
from pathlib import Path
import argparse
import ast
import hashlib
import json
from math import gcd
import time


def require(condition, label):
    if not condition:
        raise ValueError(label)


def one_layer(state, gate, parity, prime):
    output = {}
    for left in sorted({j if j % 2 == parity else j-1 for j in state}):
        source = state.get(left, [0]*4) + state.get(left+1, [0]*4)
        vector = [sum(a*b for a, b in zip(row, source)) for row in gate]
        if prime:
            vector = [v % prime for v in vector]
        for offset in (0, 1):
            local = vector[4*offset:4*offset+4]
            if any(local):
                output[left+offset] = local
    return output


def propagation_matrix(gate, first, layers, prime=None):
    columns = []
    for q in range(16):
        state = {first+q//4: [int(q % 4 == i) for i in range(4)]}
        for layer in range(layers):
            state = one_layer(state, gate, (layer+1) % 2, prime)
        columns.append(state)
    sites = sorted(set().union(*(state.keys() for state in columns)))
    rows = {(site, coordinate): [state.get(site, [0]*4)[coordinate] for state in columns]
            for site in sites for coordinate in range(4)}
    return rows


def rref(matrix, prime):
    a = [[v % prime for v in row] for row in matrix]
    width = len(a[0]) if a else 0
    pivots = []
    original_rows = list(range(len(a)))
    chosen = []
    for column in range(width):
        row = len(pivots)
        pivot = next((i for i in range(row, len(a)) if a[i][column]), None)
        if pivot is None:
            continue
        a[row], a[pivot] = a[pivot], a[row]
        original_rows[row], original_rows[pivot] = original_rows[pivot], original_rows[row]
        chosen.append(original_rows[row])
        inverse = pow(a[row][column], -1, prime)
        a[row] = [(inverse*v) % prime for v in a[row]]
        for i in range(len(a)):
            if i != row and a[i][column]:
                multiplier = a[i][column]
                a[i] = [(u-multiplier*v) % prime for u, v in zip(a[i], a[row])]
        pivots.append(column)
        if len(pivots) == width:
            break
    return a, pivots, chosen


def kernel(matrix, prime):
    reduced, pivots, selected = rref(matrix, prime)
    width = len(matrix[0])
    basis = []
    for free in range(width):
        if free in pivots:
            continue
        vector = [0]*width
        vector[free] = 1
        for i, column in enumerate(pivots):
            vector[column] = -reduced[i][free] % prime
        basis.append(vector)
    require(all(sum(a*b for a, b in zip(row, v)) % prime == 0
                for row in matrix for v in basis), 'direct kernel substitution')
    return basis, selected


def pairing(a, b, prime):
    return sum(a[i]*b[i+1]-a[i+1]*b[i] for i in range(0, 16, 2)) % prime


def determinant(matrix):
    """Fraction-free Bareiss elimination, with exact-divisibility checks."""
    a = [list(row) for row in matrix]
    n = len(a)
    sign, previous = 1, 1
    for k in range(n-1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        value = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                numerator = a[i][j]*value-a[i][k]*a[k][j]
                require(numerator % previous == 0, 'Bareiss exact division')
                a[i][j] = numerator//previous
            a[i][k] = 0
        previous = value
    return sign*a[-1][-1]


def strip_235(value):
    value = abs(value)
    require(value > 0, 'nonzero determinantal divisor')
    exponents = {}
    for prime in (2, 3, 5):
        exponent = 0
        while value % prime == 0:
            value //= prime
            exponent += 1
        exponents[str(prime)] = exponent
    return value, exponents


def extended_gcd(a, b):
    """Return nonnegative g and integers x,y with x*a+y*b=g."""
    old_r, r = abs(a), abs(b)
    old_x, x, old_y, y = 1, 0, 0, 1
    while r:
        quotient = old_r//r
        old_r, r = r, old_r-quotient*r
        old_x, x = x, old_x-quotient*x
        old_y, y = y, old_y-quotient*y
    left = old_x if a >= 0 else -old_x
    right = old_y if b >= 0 else -old_y
    require(left*a+right*b == old_r == gcd(a, b), 'extended gcd identity')
    return old_r, left, right


def exterior(rows, input_start):
    keys = [key for key in rows if not input_start <= key[0] <= input_start+3]
    return keys, [rows[key] for key in keys]


def rational_minor_certificate(matrix, keys):
    determinants = []
    divisor = 0
    coefficients = []
    seen = set()
    # A few independently selected full-rank minors usually remove all irrelevant
    # prime factors. Each recorded determinant is recomputed exactly over Z.
    for prime in (7, 11, 13, 17, 19, 23, 29, 31):
        for reverse in (False, True):
            order = list(range(len(matrix)))
            if reverse:
                order.reverse()
            _, pivots, selected = rref([matrix[i] for i in order], prime)
            require(len(pivots) == 16, 'rational t=4 rank at selection prime')
            selected = tuple(order[i] for i in selected)
            if selected in seen:
                continue
            seen.add(selected)
            value = determinant([matrix[i] for i in selected])
            require(value % prime, 'integer minor must agree with modular rank')
            divisor, left, right = extended_gcd(divisor, value)
            coefficients = [left*c for c in coefficients] + [right]
            determinants.append({'selection_prime': prime, 'reversed_rows': reverse,
                                 'rows': [list(keys[i]) for i in selected],
                                 'determinant': str(value)})
            remainder, exponents = strip_235(divisor)
            if remainder == 1:
                require(sum(c*int(d['determinant']) for c, d in zip(coefficients, determinants)) == divisor,
                        'Bezout identity for maximal minors')
                require(2**exponents['2']*3**exponents['3']*5**exponents['5'] == divisor,
                        'exact gcd prime-power factorization')
                for coefficient, record in zip(coefficients, determinants):
                    record['bezout_coefficient'] = str(coefficient)
                return {'rank': 16, 'maximal_minors': determinants,
                        'gcd_of_recorded_minors': str(divisor),
                        'gcd_prime_exponents': exponents,
                        'bezout_identity_verified': True,
                        'valid_in_every_prime_characteristic_at_least': 7}
    raise ValueError('Selected minors leave unresolved factor '+str(strip_235(divisor)[0]))


def finite_field_case(gate, prime):
    records = []
    for output_start in (0, 1):
        for t in (3, 4):
            rows = propagation_matrix(gate, output_start, 2*t, prime)
            support = sorted({site for site, coordinate in rows})
            windows = []
            for input_start in range(min(support)-3, max(support)+1):
                keys, matrix = exterior(rows, input_start)
                basis, selected = kernel(matrix, prime)
                gram = [[pairing(a, b, prime) for b in basis] for a in basis]
                symplectic_rank = len(rref(gram, prime)[1]) if gram else 0
                require(symplectic_rank % 2 == 0, 'even symplectic rank')
                record = {'input_start': input_start, 'input_start_parity': input_start % 2,
                          'exterior_rows': len(matrix),
                          'exterior_rank': 16-len(basis), 'kernel_dimension': len(basis),
                          'symplectic_rank': symplectic_rank}
                if basis:
                    record['kernel_basis'] = basis
                    record['symplectic_gram'] = gram
                if t == 4:
                    require(not basis, 'zero t=4 survivor space')
                    minor = determinant([matrix[i] for i in selected])
                    require(minor % prime, 'nonzero modular maximal minor')
                    record['minor_rows'] = [list(keys[i]) for i in selected]
                    record['minor_determinant_integer'] = str(minor)
                    record['minor_determinant_mod_p'] = minor % prime
                windows.append(record)
            records.append({'output_start': output_start, 'output_start_parity': output_start % 2,
                            'periods': t,
                            'layers': 2*t, 'propagated_support': support,
                            'input_start_range': [min(support)-3, max(support)],
                            'intervals_tested': len(windows), 'windows': windows})
    require(max(w['symplectic_rank'] for record in records if record['periods'] == 3
                for w in record['windows']) == 2, 'one quantum factor exists at t=3')
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--package', type=Path,
                        default=Path(__file__).resolve().parent.parent/'frozen')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    started = time.perf_counter()
    result = {'method': 'Single-generator absolute-site propagation; independent elimination and exact maximal minors.',
              'width': 4, 'coordinates_per_site': 4, 'output_generators': 16,
              'row_labels': ['absolute_site', 'coordinate_0_to_3'],
              'coordinate_order': ['x1', 'z1', 'x2', 'z2'],
              'column_order': 'Increasing output site, then coordinate 0,1,2,3.',
              'field_primes': {'six': 3, 'p5': 5},
              'first_backward_layer': 'odd left endpoints', 'field_cases': {}, 'source_hashes': {}}
    for name in ('six', 'p5'):
        path = args.package/'data'/(name+'.json')
        data = json.loads(path.read_text())
        result['source_hashes'][name+'.json'] = hashlib.sha256(path.read_bytes()).hexdigest()
        result['field_cases'][name] = finite_field_case(data['backward'], data['p'])
        print(name, 'PASS: t=3 and t=4, both output parities, all intersecting input intervals.', flush=True)
    path = args.package/'src/universal.py'
    tree = ast.parse(path.read_text())
    matrix = next(ast.literal_eval(node.value) for node in tree.body
                  if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
                  and node.targets[0].id == 'M')
    result['source_hashes']['universal.py'] = hashlib.sha256(path.read_bytes()).hexdigest()
    rational = []
    for output_start in (0, 1):
        rows = propagation_matrix(matrix, output_start, 8)
        support = sorted({site for site, coordinate in rows})
        windows = []
        for input_start in range(min(support)-3, max(support)+1):
            keys, exterior_matrix = exterior(rows, input_start)
            certificate = rational_minor_certificate(exterior_matrix, keys)
            certificate.update(input_start=input_start, input_start_parity=input_start % 2,
                               exterior_rows=len(exterior_matrix))
            windows.append(certificate)
        rational.append({'output_start': output_start, 'output_start_parity': output_start % 2,
                         'periods': 4, 'layers': 8,
                         'propagated_support': support, 'input_start_range': [min(support)-3, max(support)],
                         'intervals_tested': len(windows), 'windows': windows})
        print('rational t=4 output parity', output_start, 'PASS for every p>=7;', len(windows), 'intervals.', flush=True)
    result['rational_family'] = {'gate': 'M/20', 'M': matrix,
                                'integer_propagation_denominator': '20**8',
                                'integer_propagation_denominator_value': 20**8,
                                'records': rational,
                                'argument': 'Each recorded 16x16 minor is an integer determinant of the exterior of 20**8 times the rational propagation. Its recorded integer Bezout coefficients combine the signed minor determinants to their positive gcd, whose verified prime-power factorization contains only 2,3,5. At any prime p>=7 the same identity forces at least one minor to be nonzero. Thus the exterior rank is 16 and the surviving label kernel is zero at t=4.'}
    result['coverage_argument'] = (
        'The first backward layer acts on bonds with odd left endpoints. Two-site translation '
        'makes output starts 0 and 1 exhaustive. At t=4 their full propagation supports are '
        '[-8,11] and [-6,11], respectively. A four-site input interval intersects support '
        '[a,b] only if its start lies in [a-3,b], giving 23+21=44 intervals. Any disjoint '
        'interval leaves the complete propagation matrix as its exterior, which has rank '
        '16 because it contains any recorded full-rank exterior minor. Any shorter output '
        'interval is a coordinate subspace of an enclosing four-site output interval. Any '
        'shorter input interval imposes every exterior constraint of an enclosing four-site '
        'input interval and possibly additional constraints. Therefore zero kernel for all '
        'width-four pairs also gives zero kernel for both widths at most four. This finite '
        'certificate concerns t=4 only; later times require the support theorem.')
    result['elapsed_seconds'] = time.perf_counter()-started
    result['status'] = 'PASS'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    print('PASS; elapsed seconds', result['elapsed_seconds'])


if __name__ == '__main__':
    main()
