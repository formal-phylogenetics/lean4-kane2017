module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Kane2017/`
-- (`Basic/`, `External/` and the paper's library) and the paper's Solution in `palomar/`, but no
-- Challenge, which holds a copy of the paper's definitions under the library's names. Generate the
-- lines with
--   { find Kane2017 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- With several papers (references/multi-paper.md), `find ProjectName` in place of `find Kane2017`
-- lists every paper's modules and `Common/`, and the second `find` every paper's Solution.
import all Kane2017.Basic.Numerics
import all Kane2017.Defs
import all Kane2017.External.Young.Young
import all Kane2017.Section1.Clusters
import all Kane2017.Section1.Convolution
import all Kane2017.Section1.Cube
import all Kane2017.Section1.Defs
import all Kane2017.Section1.Entropy
import all Kane2017.Section1.Exponent
import all Kane2017.Section1.Numerics
import all Kane2017.Section1.OneDimBoundary
import all Kane2017.Section1.OneDimEntropy
import all Kane2017.Section1.OneDimInterior
import all Kane2017.Section1.OneDimPaper
import all Kane2017.Section1.Remark3
import all Kane2017.Section1.RemarkK.Basic
import all Kane2017.Section1.RemarkK.Conv
import all Kane2017.Section1.RemarkK.OneDim
import all Kane2017.Section1.Sharpness
import all Kane2017.Section1.Stirling
import all Kane2017.Section1.Theorem1
import all Kane2017.Section2.Elementary
import all Kane2017.Section2.Energy
import all Kane2017.Section2.Lemma8
import all Kane2017.Section2.Numerics
import all Kane2017.Section2.Remark9
import all Kane2017.Solution
import all Phylogenetics
import all Phylogenetics.Coalescent.Absorption
import all Phylogenetics.Coalescent.BinaryForest
import all Phylogenetics.Coalescent.Defs
import all Phylogenetics.Coalescent.Factorization
import all Phylogenetics.Coalescent.Forest
import all Phylogenetics.Coalescent.Lump
import all Phylogenetics.Coalescent.Outcome
import all Phylogenetics.Coalescent.PMF
import all Phylogenetics.Coalescent.Relabel
import all Phylogenetics.Coalescent.Tavare
import all Phylogenetics.Coalescent.Times.DeathProcess
import all Phylogenetics.Coalescent.Times.Forest
import all Phylogenetics.Coalescent.Times.Kingman
import all Phylogenetics.Coalescent.Times.Measurable
import all Phylogenetics.Coalescent.Times.Population
import all Phylogenetics.Coalescent.Times.Sources
import all Phylogenetics.Coalescent.Times.Topology
import all Phylogenetics.Coalescent.Trace
import all Phylogenetics.Computation.Caterpillar5
import all Phylogenetics.Computation.Codes
import all Phylogenetics.Computation.Engine
import all Phylogenetics.Computation.FiveTaxa
import all Phylogenetics.Computation.FourTaxa
import all Phylogenetics.Computation.ThreeTaxa
import all Phylogenetics.Computation.Toolkit
import all Phylogenetics.ForMathlib.Algebra.BigOperators.List
import all Phylogenetics.ForMathlib.Analysis.AnalyticZeroSet
import all Phylogenetics.ForMathlib.Analysis.MatrixExponential
import all Phylogenetics.ForMathlib.Analysis.SpecialFunctions.GibbsInequality
import all Phylogenetics.ForMathlib.Combinatorics.SimpleGraph.DeleteEdges
import all Phylogenetics.ForMathlib.Data.Fin.Basic
import all Phylogenetics.ForMathlib.Data.Fin.VecNotation
import all Phylogenetics.ForMathlib.Data.Finset.Basic
import all Phylogenetics.ForMathlib.Data.Finset.Card
import all Phylogenetics.ForMathlib.Data.Matrix.Mul
import all Phylogenetics.ForMathlib.Data.Set.Card
import all Phylogenetics.ForMathlib.Logic.Relation
import all Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise
import all Phylogenetics.ForMathlib.MeasureTheory.HaarPreimage
import all Phylogenetics.ForMathlib.MeasureTheory.WithTop
import all Phylogenetics.ForMathlib.Probability.Distributions.Exponential
import all Phylogenetics.ForMathlib.Probability.Distributions.Gaussian
import all Phylogenetics.ForMathlib.Probability.Independence.Pi
import all Phylogenetics.ForMathlib.Probability.UniformOn
import all Phylogenetics.Graph.Basic
import all Phylogenetics.Graph.Blobs
import all Phylogenetics.Graph.BridgeCutLaminar
import all Phylogenetics.Graph.Connectivity
import all Phylogenetics.Graph.CutUniqueness
import all Phylogenetics.Graph.Defs
import all Phylogenetics.Graph.Degree
import all Phylogenetics.Graph.Tree
import all Phylogenetics.Hierarchy.Basic
import all Phylogenetics.Hierarchy.Counts
import all Phylogenetics.Hierarchy.Defs
import all Phylogenetics.Hierarchy.Quartets
import all Phylogenetics.Hierarchy.RootLocation
import all Phylogenetics.Hierarchy.SpeciesTree
import all Phylogenetics.MSC.Basic
import all Phylogenetics.MSC.Classify
import all Phylogenetics.MSC.Contract
import all Phylogenetics.MSC.Defs
import all Phylogenetics.MSC.History
import all Phylogenetics.MSC.Marginal
import all Phylogenetics.MSC.MultiSample
import all Phylogenetics.MSC.Relabel
import all Phylogenetics.MSC.Shapes
import all Phylogenetics.MSC.Small
import all Phylogenetics.MSC.Times.Basic
import all Phylogenetics.MSC.Times.Defs
import all Phylogenetics.MSC.Times.Marginal
import all Phylogenetics.MSC.Times.Topology
import all Phylogenetics.Models.Distribution
import all Phylogenetics.Models.Pruning
import all Phylogenetics.Models.SiteLaw
import all Phylogenetics.Models.Substitution
import all Phylogenetics.NMSC.Analytic
import all Phylogenetics.NMSC.Basic
import all Phylogenetics.NMSC.ChoiceMetric
import all Phylogenetics.NMSC.Defs
import all Phylogenetics.NMSC.DisplayedTreeModel
import all Phylogenetics.NMSC.Exchangeability
import all Phylogenetics.NMSC.Factor
import all Phylogenetics.NMSC.Generic
import all Phylogenetics.NMSC.Glue
import all Phylogenetics.NMSC.History
import all Phylogenetics.NMSC.Induced
import all Phylogenetics.NMSC.InducedAbove
import all Phylogenetics.NMSC.InducedParams
import all Phylogenetics.NMSC.InducedRestrict
import all Phylogenetics.NMSC.InducedSuppress
import all Phylogenetics.NMSC.Inheritance
import all Phylogenetics.NMSC.Level1.Arms
import all Phylogenetics.NMSC.Level1.Basic
import all Phylogenetics.NMSC.Level1.Consistency
import all Phylogenetics.NMSC.Level1.Context
import all Phylogenetics.NMSC.Level1.Cycle
import all Phylogenetics.NMSC.Level1.Defs
import all Phylogenetics.NMSC.Level1.Displays
import all Phylogenetics.NMSC.Level1.GeneTrees
import all Phylogenetics.NMSC.Level1.General
import all Phylogenetics.NMSC.Level1.MetricCycle.Basic
import all Phylogenetics.NMSC.Level1.MetricCycle.Instance
import all Phylogenetics.NMSC.Level1.MetricCycle.RationalLengths
import all Phylogenetics.NMSC.Level1.MetricCycle.Realization
import all Phylogenetics.NMSC.Level1.MetricCycle.Reflection
import all Phylogenetics.NMSC.Level1.Process
import all Phylogenetics.NMSC.Level1.Sampling
import all Phylogenetics.NMSC.Level1.Symmetry
import all Phylogenetics.NMSC.Marginal
import all Phylogenetics.NMSC.SpeciesTree
import all Phylogenetics.NMSC.Symmetry
import all Phylogenetics.NMSC.TreeCF
import all Phylogenetics.NMSC.Witness
import all Phylogenetics.Network.AncestralRestriction
import all Phylogenetics.Network.Basic
import all Phylogenetics.Network.CutHierarchy
import all Phylogenetics.Network.Cuts
import all Phylogenetics.Network.Defs
import all Phylogenetics.Network.DeletedArcs
import all Phylogenetics.Network.Induced
import all Phylogenetics.Network.InducedMetric
import all Phylogenetics.Network.Level1.CyclicOrder
import all Phylogenetics.Network.Level1.Defs
import all Phylogenetics.Network.Level1.Digraph.Basic
import all Phylogenetics.Network.Level1.Digraph.Complete
import all Phylogenetics.Network.Level1.Digraph.CompleteCycle
import all Phylogenetics.Network.Level1.Digraph.CompleteDesc
import all Phylogenetics.Network.Level1.Digraph.CompleteEmbed
import all Phylogenetics.Network.Level1.Digraph.Correspondence
import all Phylogenetics.Network.Level1.Digraph.CycleHybrid
import all Phylogenetics.Network.Level1.Digraph.Defs
import all Phylogenetics.Network.Level1.Digraph.Invariance
import all Phylogenetics.Network.Level1.Digraph.Invariant
import all Phylogenetics.Network.Level1.Digraph.InvariantCycle
import all Phylogenetics.Network.Level1.Digraph.InvariantSide
import all Phylogenetics.Network.Level1.Digraph.InvariantTree
import all Phylogenetics.Network.Level1.Digraph.OfNet
import all Phylogenetics.Network.Level1.Digraph.Sound
import all Phylogenetics.Network.Level1.LevelOne
import all Phylogenetics.Network.Level1.ToRootedNetwork
import all Phylogenetics.Network.OfHierarchy
import all Phylogenetics.Network.PendantCuts
import all Phylogenetics.Network.Quartets
import all Phylogenetics.Network.Semidirected
import all Phylogenetics.Network.TreeOfBlobs
import all Phylogenetics.Tree.AstralDP
import all Phylogenetics.Tree.Defs
import all Phylogenetics.Tree.Detach
import all Phylogenetics.Tree.FourPoint
import all Phylogenetics.Tree.GeneTree.AnchorNode
import all Phylogenetics.Tree.GeneTree.Annotate
import all Phylogenetics.Tree.GeneTree.Basic
import all Phylogenetics.Tree.GeneTree.Quartets
import all Phylogenetics.Tree.GeneTree.Timed
import all Phylogenetics.Tree.GeneTree.TimedInduce
import all Phylogenetics.Tree.GeneTree.TimedPaths
import all Phylogenetics.Tree.GeneTree.Vertices
import all Phylogenetics.Tree.Metric
import all Phylogenetics.Tree.NNI
import all Phylogenetics.Tree.NeighborJoining
import all Phylogenetics.Tree.RobinsonFoulds
import all Phylogenetics.Tree.Splice
import all Phylogenetics.Tree.Splits
import all Phylogenetics.Tree.SplitsEquivalence
import all Phylogenetics.Tree.Star
import all Phylogenetics.Tree.XTree
import all PhyloSpeciesTree

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

To adapt: generate the `import all` lines, fill in the three lists, and set `isLibraryModule`:
with one paper, every module under the root `Kane2017` but the Challenge; with several, the root
`ProjectName` and each paper's Solution module.
Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("young", ``External.Young.young_three_halves),
   ("stirling", ``Kane2017.stirling_log)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("p:value", ``Kane2017.p_value),
   ("main", ``Kane2017.theorem1),
   ("main:indicator", ``Kane2017.theorem1_finset),
   ("main:finite", ``Kane2017.partition_collapse_iff),
   ("main:cells", ``Kane2017.card_cells_le),
   ("main:sharp", ``Kane2017.theorem1_sharp),
   ("sharp:count", ``Kane2017.card_partitionTriples_sharpFamily),
   ("sharp:card", ``Kane2017.card_sharpFamily),
   ("sharp:splits", ``Kane2017.splits_sharpFamily),
   ("sharp:asym", ``Kane2017.sharp_asymptotics),
   ("aaa-triv", ``Kane2017.trivial_bound_sets),
   ("astral:pairs", ``Kane2017.astral_pairs),
   ("conv", ``Kane2017.theorem2_cube),
   ("conv:subsets", ``Kane2017.theorem2),
   ("rem:young", ``Kane2017.remark3),
   ("rem:young:lt", ``Kane2017.remark3_le),
   ("rem:young:triv", ``Kane2017.remark3_trivial),
   ("rem:three", ``Kane2017.remark4),
   ("prop:tensor", ``Kane2017.convEstimate_sum),
   ("n1", ``Kane2017.convEstimate_unit),
   ("abc", ``Kane2017.inequality4),
   ("abc:eq", ``Kane2017.inequality4_eq),
   ("abc:sharp", ``Kane2017.inequality4_sharp),
   ("abc:face0", ``Kane2017.face_zero),
   ("abc:corner", ``Kane2017.corner),
   ("abc:corner:le", ``Kane2017.corner_le),
   ("abc:corner:prod", ``Kane2017.corner_prod),
   ("abc:corner:concave", ``Kane2017.corner_concave),
   ("abc:corner:amgm", ``Kane2017.corner_amgm),
   ("abc:small", ``Kane2017.small),
   ("bcp", ``Kane2017.face_one),
   ("bcp:cs", ``Kane2017.face_one_sqrt),
   ("abc:large", ``Kane2017.outside),
   ("abc:rewrite", ``Kane2017.rewrite_sum),
   ("f:pos", ``Kane2017.fK_pos),
   ("xyz", ``Kane2017.xOf_mem_six),
   ("fpx", ``Kane2017.nonneg_of_crit),
   ("fpx:rewrite", ``Kane2017.rewrite_F),
   ("fpx:crit", ``Kane2017.Fp_nonneg_of_crit),
   ("xyo", ``Kane2017.isCrit_of_partials),
   ("xyo:deriv", ``Kane2017.hasDerivAt_fK),
   ("phi:shape", ``Kane2017.phi_two_of_three),
   ("phi:anti", ``Kane2017.phi_strictAntiOn),
   ("phi:mono", ``Kane2017.phi_strictMonoOn),
   ("up", ``Kane2017.up_of_crit),
   ("up:roots", ``Kane2017.up_roots),
   ("up:convex", ``Kane2017.gU_convexOn),
   ("up:values", ``Kane2017.gU_two_zero),
   ("up:large", ``Kane2017.gU_large),
   ("up:value", ``Kane2017.up_second_value),
   ("crit:values", ``Kane2017.crit_xx),
   ("crit:first", ``Kane2017.crit_first),
   ("crit:first:value", ``Kane2017.crit_first_value),
   ("crit:second", ``Kane2017.crit_second_values),
   ("rem:k", ``Kane2017.remark6_conv),
   ("rem:k:sets", ``Kane2017.remark6_sets),
   ("rem:k:p", ``Kane2017.pK_bounds),
   ("rem:k:tensor", ``Kane2017.convKEstimate_sum),
   ("rem:k:n1", ``Kane2017.convKEstimate_unit_of),
   ("rem:k:onedim", ``Kane2017.inequalityK),
   ("rem:k:boundary", ``Kane2017.lhsK_boundary),
   ("rem:k:rewrite", ``Kane2017.lhsK_le_one_iff),
   ("rem:k:crit", ``Kane2017.isCritK_of_isLocalMin),
   ("rem:k:twovalues", ``Kane2017.isCritK_two_values),
   ("rem:k:system", ``Kane2017.critK_system),
   ("rem:k:dvdu", ``Kane2017.uCurve_deriv),
   ("rem:k:d2vdu2", ``Kane2017.uCurve_concave_one),
   ("rem:k:d2vdu2:false", ``Kane2017.uCurve_not_concave),
   ("rem:k:d2vdu2:formula", ``Kane2017.uCurve_formula_false),
   ("rem:k:two", ``Kane2017.system_one_roots),
   ("rem:k:zero", ``Kane2017.FK_symm),
   ("rem:k:localmin", ``Kane2017.GK_localMin),
   ("rem:k:pos", ``Kane2017.FK_pos_other),
   ("energy:p", ``Kane2017.pE_value),
   ("energy:triv", ``Kane2017.energy_le_cube),
   ("energy:group", ``Kane2017.energy_subgroup),
   ("energy", ``Kane2017.theorem7),
   ("energy:sharp", ``Kane2017.theorem7_sharp),
   ("energy:cube", ``Kane2017.energy_cubeSet),
   ("energy:split", ``Kane2017.energy_split),
   ("energy:cs", ``Kane2017.solutions4_le_sqrt),
   ("elem", ``Kane2017.lemma8),
   ("elem:scale", ``Kane2017.lemma8_of_unit),
   ("elem:zero", ``Kane2017.elem_near_zero),
   ("elem:one", ``Kane2017.elem_near_one),
   ("elem:one:derivs", ``Kane2017.elem_at_one),
   ("elem:one:values", ``Kane2017.elem_at_one_values),
   ("x1", ``Kane2017.elem_crit),
   ("elem:concave", ``Kane2017.elemL_strictConcaveOn),
   ("elem:d2", ``Kane2017.elemL_second_deriv),
   ("elem:false", ``Kane2017.elem_step_false),
   ("elem:bracket", ``Kane2017.elem_bracket_neg),
   ("elem:roots", ``Kane2017.elem_roots),
   ("elem:value", ``Kane2017.elem_root_values),
   ("rem:l2", ``Kane2017.remark9_l2),
   ("rem:l2:split", ``Kane2017.remark9_step),
   ("rem:l2:four", ``Kane2017.remark9_four),
   ("rem:l2:count", ``Kane2017.remark9_count),
   ("young", ``External.Young.young_three_halves),
   ("stirling", ``Kane2017.stirling_log)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Kane2017/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Kane2017Challenge.p_value,
   ``Kane2017Challenge.theorem1,
   ``Kane2017Challenge.theorem1_sharp,
   ``Kane2017Challenge.trivial_bound,
   ``Kane2017Challenge.remark4,
   ``Kane2017Challenge.theorem2,
   ``Kane2017Challenge.inequality4,
   ``Kane2017Challenge.inequality4_eq,
   ``Kane2017Challenge.inequality4_sharp,
   ``Kane2017Challenge.remark6_conv,
   ``Kane2017Challenge.remark6_sets,
   ``Kane2017Challenge.pE_value,
   ``Kane2017Challenge.energy_trivial,
   ``Kane2017Challenge.energy_group,
   ``Kane2017Challenge.theorem7,
   ``Kane2017Challenge.theorem7_sharp,
   ``Kane2017Challenge.lemma8,
   ``Kane2017Challenge.remark9_l2,
   ``Kane2017Challenge.remark9_four,
   ``Kane2017Challenge.remark9_count,
   ``Kane2017Challenge.pK_three,
   ``Kane2017Challenge.conv_one,
   ``Kane2017Challenge.energy_cube_one]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Kane2017` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Kane2017).isPrefixOf m && m != `Kane2017.Challenge) ||
    (`Phylogenetics).isPrefixOf m || (`PhyloSpeciesTree).isPrefixOf m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
