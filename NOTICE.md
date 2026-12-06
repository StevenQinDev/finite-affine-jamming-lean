# Provenance and references

This distribution includes code from Quinn Halstead's [4D T/O Lean development](https://github.com/QuinnHalstead/torquato-stillinger-2003-lean4/tree/07c4a36fdb4fcfc13527dd6cb983ed79999d855e), distributed under the [Apache License 2.0](LICENSE). The upstream baseline is commit `07c4a36fdb4fcfc13527dd6cb983ed79999d855e` (committed November 27, 2026 UTC; `CITATION.cff` `date-released` November 28, 2026). Upstream supplied the stacking geometry, saturation results, stress and periodic rigidity calculations, and the initial fluctuation analysis.

StevenQinDev's subsequent Lean development links actual spatial ball counts on a fixed word to finite-region local isolation. The root module assembles the public statement. The root library is named `FiniteAffineJamming`; internal upstream declaration names are retained where unchanged. The scope of this distribution's scientific claim is the boundary convention in that root module.

- S. Torquato and F. H. Stillinger, *Local density fluctuations, hyperuniformity, and order metrics* (2003), §V.A. [DOI](https://doi.org/10.1103/PhysRevE.68.041113)
- D. Lin, *Strict jamming without hyperuniformity: complete sphere crystals and hard-sphere ensembles*, with the companion paper *Strict jamming and structural completeness do not imply hyperuniformity*, v2.0.0 (December 2, 2026). See the companion paper's explicit finite-region convention. [Zenodo](https://doi.org/10.5281/zenodo.24739927)
- For geometric antecedents of the layered construction, see J. H. Conway and N. J. A. Sloane, *What are all the best sphere packings in low dimensions?* (1995), and Henry Cohn and Isaac Rajagopal, *Variations on five-dimensional sphere packings* (2024), §4.1. [Cohn–Rajagopal](https://arxiv.org/abs/2412.00937)

AI tools assisted with proof development, repository maintenance and documentation.
