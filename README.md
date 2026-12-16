# Finite-width signals and quantum recovery in perfect Clifford circuits

**Matthew Protti** · Independent researcher, Calgary, Canada

Version 1.0 · Manuscripts dated 16 December 2026 · Preprint and research supplement · Not peer reviewed

[Read the preprint (33 pages)](Finite-width-signals.pdf) · [Read the odd-prime supplement (85 pages)](Quantum-Windows-Odd-Primes.pdf) · [Reproduce the checks](REPRODUCE.md) · [Licences](RELEASE_TERMS.md)

A circuit may carry a perfectly readable signal without carrying an unknown quantum state. These papers ask how many adjacent sites a receiver needs and how long a smaller window can remain useful.

## The main result

Take a brickwork circuit built from a single repeated perfect Clifford gate. Each physical site contains *m* systems of the same odd prime dimension *p*. If a finite Weyl pattern returns up to translation, there is a nonzero witness spanning at most **2m + 1 physical sites** at the same tested time and signed displacement. Its least return time may be shorter. The span counts gaps.

For one elementary system per site, every admissible gate allows exact recovery of a qudit at four layers for a suitable pair of four-site intervals. At **five layers and beyond**, every channel between intervals of width at most four breaks entanglement. Some classical information can survive. A finite traveller exists exactly when a fixed sender can sustain recovery through five-site windows at every integer period. The output and decoder may move or change.

The channel statements use an independently maximally mixed exterior, known gates, local encoding and decoding, and no side channel or preshared entanglement. A period of the homogeneous circuit is two layers.

With one repeated gate and one qudit per site, four sites at each end can transmit a qudit through four layers. From the fifth layer on, a classical signal can survive, but entanglement cannot.

| Question | Where to look in the preprint |
| --- | --- |
| How short can a returning pattern be? | Theorem 2.2, p. 4 |
| When do five sites suffice? | Section 3 and Theorem 4.2 |
| Why does the obstruction start at the fifth layer? | pp. 28–32, sharpening the whole-period statement |
| What changes when the gate varies by layer? | p. 33, a fixed three-site sender for each prime at least five |
| Which transfer claim is being tested? | Section 9, specifically [Borsi and Pozsgay, arXiv v3, p. 4 after Eq. (15)](https://arxiv.org/pdf/2201.07768v3#page=4) |

## Odd-prime companion

[*Recovery lifetimes and periodic gates in perfect Clifford circuits*](Quantum-Windows-Odd-Primes.pdf) collects six studies. Page 2 introduces the prior work, assumptions and authorship. The page ranges below count from the cover. Each study also has local page numbers.

| PDF pages | Study | Question |
| --- | --- | --- |
| 3–9 | Channels | Which classical and quantum registers survive together? |
| 10–23 | Travellers | How do two directions and the dimension-nine example behave? |
| 24–38 | Lifetimes | When can a four-site channel carry its last temporary qudit or digit? |
| 39–61 | Periods | Which periodic schedules transmit, and how many are there? |
| 62–73 | Timing | How long can a signal survive at a fixed receiver phase? |
| 74–85 | Signed survivors | What do signed counts and samples tell us about the gate population? |

For a repeated gate that eventually loses every four-site signal, the sharp last depths of a qudit and a classical digit are **2m + 2** and **2m + 3** layers. These tests allow different codes and placements at different depths. In the period-three example the same encoder works at every depth. The main paper and *Periods* share that example.

## Evidence and authorship

The [Lean project](lean/README.md) covers the finite-width theorem for the alternating label circuit. Section 10 explains the mathematical and computational steps outside its scope. This edition includes selected checks for the main paper. The supplement cites additional research records and code that are outside this edition. Its mathematical arguments are in the PDF.

Matthew Protti takes responsibility for both works. ChatGPT and Codex contributed to conjectures, proofs, checks, searches, formalization and writing. The companion also describes DeepSeek's role in the shear and counting problem. See the preprint on p. 23 and the companion on p. 2. These are author-side checks. Independent review remains open.

## Citation

Cite the work you use by title, Matthew Protti, 2026, version 1.0, and the relevant theorem or study. The [versioned record](https://github.com/matthewprotti/quantum-windows-publication/releases/tag/v1.0.0) groups the two works and the verification materials. The [file manifest](SHA256SUMS) covers the files in this edition except the manifest itself.
