# Checking the results

Use a clean copy of the repository or extract the versioned ZIP into an empty directory. Run the commands from the directory containing this file. Use Python with assertions enabled.

## Verify the files

```sh
python3 -B verify.py --hash-only
```

This checks the top-level SHA-256 manifest and the second manifest inside `frozen/`. A manifest detects changes relative to its contents. To authenticate a download, compare it with the digest of the asset in the GitHub release.

## Recompute selected results

The tested environment uses CPython 3.12 and a C++17 compiler called `c++`. In a fresh Python environment run

```sh
python3 -m pip install -r requirements.txt
python3 -B verify.py
```

The script puts C++ binaries in a temporary directory. The checks take their assumptions and gate conventions from the article. A successful run tests the calculations listed here.

| Check | Expected observation |
| --- | --- |
| [Qutrit gates](checks/check_H3.cpp) | Both start parities, 13,824 gates, 181,370,880 nonzero initial label cases. All gates admit a noncommuting pair at four layers. None does at five or six. See [counts](checks/four-site.txt). |
| [Marked histories](checks/check_H4.cpp) | Filters give 25,272, 16,038, 3,616 and 28. The final split 8, 4, 16 counts marked records. See [counts](checks/cyclic.txt). |
| [Direct transfer](checks/check_H5.py) and [index conventions](checks/transfer.py) | Multiplicities 6, 3, 72 at +1, −1 and 0. The alternative index convention has the same spectrum for this example but different entries. |
| [Moving edges](checks/check_edges.py) and [forward example](checks/forward.py) | Edge tests for the displayed gates and a basis-state check of the period-three example, including a deliberately wrong inverse. |
| [Rank calculation](round3_checks/finite_time_rank_check.py) and [second implementation](round3_checks/second_impl_rank_check.py) | The second implementation evaluates 94 signed minors and 44 integer identities against the [rank certificates](round3_checks/finite_time_ranks.json). |
| [Rotated gate](checks/contrast.py) and [observation matrices](checks/make_data.py) | Direct propagation for 24 translations, 44 four-period placements of the rotated gate and six observation certificates. Compare [control](checks/control.json) and [observations](checks/observations.json). |

The two matrix checks take the printed matrices as their argument. They can be run individually.

```sh
python3 -B checks/contrast.py checks/generated_certificates.tex
python3 -B checks/make_data.py checks/generated_certificates.tex
```

The preprint's short data paths such as `data/local_maps.json`, `p5.json` and `orbits.json` refer to [frozen/data](frozen/data). The exploratory programs `audit.py` and `width.cpp` are in [frozen/src](frozen/src). The latter directory preserves source files from the search. Some expect a particular working directory or write data. Use the commands above for the selected replay.

## Formal scope

The [Lean instructions](lean/README.md) specify Lean 4.33.1, the Mathlib revision, required imports, checks and the command for a fresh kernel replay. The archived receipts record earlier runs. The theorem `Quantum.Frame.physical_width` concerns labels on the integer line. Its 125-declaration project does not prove the entire paper, its later supplements or the full odd-prime volume. The later project names and theorem identifiers in the two PDFs refer to separate records.
