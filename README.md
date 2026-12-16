# Counting labeled perfect matchings with bounded codegree

## Original statement

For fixed $r\ge3$ there is $C_r>0$ such that if $\delta=(1+\binom r2\Delta_2)/K\le1/2$, then the number of labeled perfect matchings is at most $(K/e^{r-1})^{N/r}\exp(C_r N\delta^{1/(r-1)})$.

## Source or original work

Guo, Kuang and Wang give the proof in the cited edition.

## Definitions and assumptions

Use a finite $r$-uniform multihypergraph on $N$ vertices with distinct edge labels, maximum degree at most $K>0$ and maximum pair codegree $\Delta_2$, counting multiplicity. A perfect matching covers each vertex exactly once.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On some problems of subcube partitions

https://arxiv.org/pdf/2612.06977v1

File SHA-256: 7910b2d62731cc1805027b4c153c29045c5f75af0f08e5a6210fd5f400b5b1cb

p. 21, Lemma A.1

Lemma A.1 . Fix an integer r\geq 3 . Let \mathcal{H} be an r -uniform multihypergraph on N vertices, with distinguishable parallel edges, maximum degree at most K , and maximum codegree \Delta_{2} , both counted with multiplicities. If the ratio satisfies \delta=\frac{1+\binom{r}{2}\Delta_{2}}{K}\leq\frac{1}{2}, then its number M(\mathcal{H}) of labeled perfect matchings satisfies M(\mathcal{H})\leq\left(\frac{K}{e^{r-1}}\right)^{N/r}\exp\bigl(O_{r}(N\delta^{1/(r-1)})\bigr). (A.1)
