# Minor corrections in arXiv v2

In the introduction, read the earlier square-free estimate (1) as applying to sufficiently large $n$. An all-$n$ interpretation would already fail at $\ell=6$ and $n=3$: the three singletons give three members, while $6-2\log_2 3<3$. For each fixed modulus covered by Theorem 1.2, that theorem implies (1) as soon as $\omega\log_2 n\ge11$ and $n\ge4$. [Introduction](https://arxiv.org/html/2509.00586v2#S1) · [Theorem 1.2](Oddtown/UpperTheorem.lean#L90)

In the proof of Lemma 3.4, the second pigeonhole step describes a set of size $n^{1/5}$. Use “a set of size **at least** $n^{1/5}$.” The count is integral and the rest of the proof uses this lower bound. [Lemma 3.4](https://arxiv.org/html/2509.00586v2#S3.Thmtheorem4) · [Repeated-column argument](Oddtown/RepeatedColumns.lean)
