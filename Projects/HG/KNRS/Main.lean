import Projects.HG.KNRS.Collision
import Projects.HG.KNRS.HalfConvolution
import Projects.HG.KNRS.PaperGain
import Projects.HG.KNRS.RankOneCount
import Projects.HG.KNRS.FieldLimits
import Projects.HG.KNRS.RoleCounts
import Projects.HG.KNRS.MiddleWeight
import Projects.HG.KNRS.MixedMoments
import Projects.HG.KNRS.Planar
import Projects.HG.KNRS.ImLiLiu
import Projects.HG.KNRS.IntervalCP
import Projects.HG.KNRS.TheoremC
import Projects.HG.KNRS.Treewidth

/-!
# Counterexamples to the KNRS Conjecture

Lean formalization of the 13 December 2026 paper.
See the repository README for the correspondence with the manuscript
and for the alternative arguments used here.

* `HG.KNRS.Tetra.theoremA` gives the 22-vertex example.
* `HG.KNRS.Tetra.Family.theoremB` gives the common sequence for all three limits.
* `HG.KNRS.theoremC` gives the three least cycle ranks.
* `HG.KNRS.theoremD` and `HG.KNRS.necessary_treewidth` concern subdivisions.
-/
