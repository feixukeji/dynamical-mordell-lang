#!/usr/bin/env bash
# Isolate the older toolchain used for the paper's geometric input.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-"$here/.lake/replay"}
mkdir -p "$work"
cd "$work"
work=$PWD
pin=d8a83e95f2784780115951f4e26343f0de305676
if [[ ! -d oai/.git ]]; then
    git init -q oai
    git -C oai remote add origin https://github.com/openai/math.git
    git -C oai sparse-checkout init --cone
    git -C oai sparse-checkout set lean/OAI
    git -C oai fetch --depth=1 --filter=blob:none origin "$pin"
    git -C oai checkout -q --detach FETCH_HEAD
fi
test "$(git -C oai rev-parse HEAD)" = "$pin"
git -C oai diff --exit-code HEAD -- lean/OAI
echo "OAI $pin"
mkdir -p proof
cd proof
for file in lean-toolchain lakefile.toml lake-manifest.json; do
    if [[ -e "$file" ]]; then cmp "$here/$file" "$file"; else cp "$here/$file" .; fi
done
if [[ ! -e OAI ]]; then ln -s ../oai/lean/OAI OAI; fi
test "$(cd OAI && pwd -P)" = "$(cd ../oai/lean/OAI && pwd -P)"
lean --version
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-12}
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean ]]; then lake exe cache get; fi
lake build OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper \
    OAI.NumberTheory.Transcendence.Modularity.EC.Charts \
    OAI.NumberTheory.Transcendence.Modularity.EC.Cursor \
    OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.ProductRigidity \
    OAI.NumberTheory.Transcendence.Geo.Point.Section \
    OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers \
    OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom \
    OAI.NumberTheory.Transcendence.MixedTate.AV.Division \
    Mathlib.AlgebraicGeometry.Morphisms.FlatDescent Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent \
    Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant Mathlib.AlgebraicGeometry.Sites.Fpqc \
    Mathlib.RingTheory.Etale.Field \
    Mathlib.Order.Filter.AtTopBot.Prod \
    Mathlib.Data.Set.Finite.Basic Mathlib.Logic.Function.Basic \
    Mathlib.Algebra.Polynomial.Monic Mathlib.RingTheory.IntegralClosure.IntegrallyClosed \
    Mathlib.RingTheory.Adjoin.Basic \
    Mathlib.RingTheory.Flat.TorsionFree \
    Mathlib.AlgebraicGeometry.Morphisms.IsIso \
    Mathlib.Algebra.Polynomial.Reverse Mathlib.Algebra.Polynomial.Roots \
    Mathlib.LinearAlgebra.QuadraticForm.AlgClosed Mathlib.RingTheory.Polynomial.Resultant.Basic \
    Mathlib.LinearAlgebra.Matrix.Adjugate Mathlib.LinearAlgebra.Matrix.Determinant.Basic \
    Mathlib.LinearAlgebra.Eigenspace.Triangularizable Mathlib.LinearAlgebra.Quotient.Basic \
    Mathlib.RingTheory.Length Mathlib.RingTheory.LocalRing.Length \
    Mathlib.Data.Set.Card Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs \
    Mathlib.Algebra.CharZero.Infinite Mathlib.Algebra.MvPolynomial.Division \
    Mathlib.Algebra.MvPolynomial.Funext Mathlib.Algebra.Polynomial.Derivative \
    Mathlib.Algebra.Polynomial.Homogenize Mathlib.AlgebraicGeometry.FunctionField \
    Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra Mathlib.FieldTheory.Minpoly.Field \
    Mathlib.Order.Fin.SuccAboveOrderIso Mathlib.RingTheory.MvPolynomial.EulerIdentity \
    Mathlib.RingTheory.MvPolynomial.Homogeneous \
    Mathlib.Analysis.Real.Sqrt Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure \
    Mathlib.Algebra.MvPolynomial.Nilpotent Mathlib.Algebra.MvPolynomial.PDeriv \
    Mathlib.Algebra.Polynomial.Degree.Lemmas Mathlib.Algebra.Polynomial.FieldDivision \
    Mathlib.Algebra.Polynomial.Monomial Mathlib.FieldTheory.AlgebraicClosure \
    Mathlib.FieldTheory.Perfect Mathlib.FieldTheory.RatFunc.Luroth \
    Mathlib.LinearAlgebra.Basis.VectorSpace Mathlib.LinearAlgebra.Dimension.Finrank \
    Mathlib.LinearAlgebra.Dimension.RankNullity Mathlib.LinearAlgebra.FiniteDimensional.Basic \
    Mathlib.RingTheory.Algebraic.Basic Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis \
    Mathlib.RingTheory.Derivation.Basic Mathlib.RingTheory.Derivation.MapCoeffs \
    Mathlib.RingTheory.Etale.Kaehler Mathlib.RingTheory.Ideal.Operations \
    Mathlib.RingTheory.Localization.Module Mathlib.RingTheory.Polynomial.Basic \
    Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity \
    Mathlib.Algebra.Algebra.Basic Mathlib.Algebra.BigOperators.Fin \
    Mathlib.Algebra.MvPolynomial.Basic Mathlib.Algebra.MvPolynomial.CommRing \
    Mathlib.Algebra.MvPolynomial.Degrees Mathlib.Algebra.MvPolynomial.Eval \
    Mathlib.Algebra.MvPolynomial.Monad Mathlib.Algebra.MvPolynomial.NoZeroDivisors \
    Mathlib.Algebra.Order.AddGroupWithTop Mathlib.Algebra.Order.BigOperators.Group.Finset \
    Mathlib.Algebra.Order.Floor.Ring Mathlib.Algebra.Polynomial.AlgebraMap \
    Mathlib.Algebra.Polynomial.Degree.TrailingDegree Mathlib.Algebra.Polynomial.Div \
    Mathlib.Algebra.Polynomial.Splits Mathlib.Analysis.SpecificLimits.Basic \
    Mathlib.Basic.Real.Basic Mathlib.Data.Nat.GCD.Basic \
    Mathlib.Data.Rat.Floor Mathlib.FieldTheory.IntermediateField.Adjoin.Basic \
    Mathlib.FieldTheory.IsAlgClosed.Basic Mathlib.LinearAlgebra.Dimension.Constructions \
    Mathlib.LinearAlgebra.Matrix.DotProduct Mathlib.LinearAlgebra.Matrix.Symmetric \
    Mathlib.LinearAlgebra.Projection Mathlib.NumberTheory.Real.Irrational \
    Mathlib.RingTheory.Ideal.KrullsHeightTheorem Mathlib.RingTheory.Localization.AtPrime.Basic \
    Mathlib.RingTheory.Localization.FractionRing Mathlib.RingTheory.Polynomial.UniqueFactorization \
    Mathlib.RingTheory.Valuation.Basic Mathlib.Tactic.FieldSimp \
    Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith \
    Mathlib.Tactic.LinearCombination Mathlib.Tactic.NormNum \
    Mathlib.Tactic.Positivity Mathlib.Tactic.Ring \
    Mathlib.Topology.Algebra.Group.SubmonoidClosure Mathlib.Topology.Algebra.Ring.Real \
    Mathlib.Topology.Instances.AddCircle.DenseSubgroup Mathlib.Topology.Instances.AddCircle.Real \
    Mathlib.Topology.Instances.Rat Mathlib.Topology.Order.Lattice \
    Mathlib.RingTheory.DiscreteValuationRing.Basic Mathlib.RingTheory.UniqueFactorizationDomain.Basic \
    Mathlib.Algebra.Module.Submodule.Union Mathlib.Analysis.Subadditive Mathlib.Analysis.SpecialFunctions.Log.Basic \
    Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.LinearAlgebra.FiniteDimensional.Lemmas \
    Mathlib.RingTheory.Ideal.Cotangent Mathlib.AlgebraicGeometry.PullbackCarrier Mathlib.AlgebraicGeometry.AlgClosed.Basic \
    Mathlib.RingTheory.Unramified.LocalRing Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra Mathlib.RingTheory.OrderOfVanishing.Basic \
    Mathlib.FieldTheory.FinTrdeg Mathlib.FieldTheory.RatFunc.AsPolynomial \
    OAI.NumberTheory.Vojta.Geometry.HeightAndFiniteness \
    OAI.NumberTheory.Transcendence.Geo.An.SmoothLift \
    OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria \
    OAI.NumberTheory.Transcendence.Fields.Kaehler \
    OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula \
    OAI.NumberTheory.Vojta.Geometry.Birational.PoleCriterion \
    OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials \
    OAI.NumberTheory.Transcendence.Geo.Smooth.Shrink \
    OAI.NumberTheory.Transcendence.Geo.Smooth.PD \
    OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity \
    OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary \
    OAI.NumberTheory.Vojta.Geometry.Numerical.RationalEffectivity \
    OAI.NumberTheory.Vojta.Geometry.Birational.Existence \
    OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank \
    OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy \
    OAI.NumberTheory.Vojta.Geometry.Exceptional.ResolutionIndependence \
    OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality \
    OAI.NumberTheory.Transcendence.Geo.Scheme.RankComp \
    OAI.NumberTheory.Transcendence.Geo.PD.Equations \
    OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda \
    OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose \
    OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionTransport \
    OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting \
    OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems \
    OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations \
    OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots \
    OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations \
    OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension \
    OAI.NumberTheory.Vojta.ValuativeCriterion \
    OAI.NumberTheory.Transcendence.Geo.Point.AChart \
    OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension \
    OAI.NumberTheory.Vojta.Geometry.Scheme.IntegralSaturation \
    OAI.NumberTheory.Transcendence.Geo.Smooth.Regular \
    OAI.NumberTheory.Transcendence.Geo.Proj.Dimension \
    OAI.NumberTheory.Transcendence.Geo.Proj.RelHyperplane \
    OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced \
    OAI.NumberTheory.Transcendence.Geo.Smooth.Basic \
    OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line \
    OAI.NumberTheory.Transcendence.Geo.Proj.RelMat \
    OAI.NumberTheory.Transcendence.Geo.Point.Local \
    OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree \
    OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion \
    OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension \
    OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs \
    OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus \
    OAI.NumberTheory.Transcendence.Geo.Cycle.Family \
    OAI.NumberTheory.Transcendence.Geo.Log.Pole \
    OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth \
    OAI.NumberTheory.Transcendence.Geo.Smooth.Difference \
    OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial \
    OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support \
    OAI.NumberTheory.Vojta.Geometry.Scheme.Image \
    OAI.NumberTheory.Transcendence.Geo.Point.Params \
    OAI.NumberTheory.Vojta.Geometry.Numerical.FiniteDimension \
    OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume \
    OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic \
    OAI.NumberTheory.Transcendence.Arith.Local.Adic \
    OAI.NumberTheory.PadicHodge.PeriodInvariants.FiniteEtaleWittLift \
    OAI.Algebra.LocalRing.HenselianLifting
deps=$(lake env printenv LEAN_PATH)
test -n "$deps"
out=$(mktemp -d "$work/replay.XXXXXX")
echo "DML build $out"
cp lean-toolchain "$out/"
cd "$out"
mkdir DML
cp "$here/../DML/"{Returns,Dense,Components,Surface,Backward,Schemes,Restriction,Height,Peaks,SelectedChain,HeightLimit,Expanding,Sparse,Divided,Interpolation,Padic,LocalReturn,ResidueCycle,Precision,AffineCycle,History,LocalBackward}.lean DML/
# Mathlib 4.34.1 calls this valuation and the factorial bound padicValNat.
sed 's/multiplicity/padicValNat/g' DML/Padic.lean > Padic.compat
mv Padic.compat DML/Padic.lean
cp "$here"/*.lean .
# Copy top-level Rapid.lean so `import Rapid` resolves cleanly (no unknown module prefix).
cp "$here/../DML/Rapid.lean" Rapid.lean
bash "$here/units.sh"
export LEAN_PATH="$deps:$out"
modules=(
         AlgebraicInvariants BinaryRoot BlowupWeights BoundedSlope CanonicalBound ChartGeneration CubicChartField CurveBirationalRecognition
         DML.Divided DML.Height DML.Peaks DML.Returns DML.Dense DML.Components DML.Interpolation DML.Padic
         DML.LocalReturn DML.ResidueCycle DML.AffineCycle DML.History DML.Precision DML.LocalBackward DML.Surface DML.Backward
         DML.Schemes DML.Restriction DML.SelectedChain DML.HeightLimit DML.Expanding DML.Sparse DerivationSeparation ExceptionalGram
         ExceptionalMatrix ExceptionalPairing DualExceptional CurveRatios FiniteAncestors FiniteGroupAction FiniteGroupActionHelpers FiniteGroupActionUnivar
         FiniteGroupActionUnivarAdd FiniteGroupActionPderivAdd FiniteGroupActionRigidity FiniteGroupActionLos FiniteGroupActionDescent FiniteGroupActionRigidityBase FiniteGroupActionRigidityGaGm FixedCoverGalois
         GroupDivisionLift HigherModelsOrdering IndependentLift JetDivision JetRemainder KodairaHOneVanish LangOrbit LogDependence
         LogPole LogDifferential LogLine CurveUnits MatrixSpectrum MonomialValues ExceptionalOrder ExceptionalFractions
         ExceptionalPrime ExceptionalRing FractionOrder HeavyCoordinate IntegralDerivative IrrationalWeight NefApproximation NefIntegral
         OrbitThree PairPowers PlaneClass PoleOrderCubic RankOneFactors Rapid RayReflection Residue
         Main Marked OpenModel PolarizedHeight EquationElimination ReturnCycleLinearAlgebra ReturnTwoContracting ReturnResidueClass
         SimpleInvariant SimultaneousMarkings FiniteGroupActionAssembly SkewLinearRecurrence SliceDegree SliceResultant SmallEquation ProjectiveEquations
         PencilBezout PencilHeight PencilDegree StalkDifference StalkDML FormalDisc TamePurity TameLiftCore
         Target Normalize Remaining ClosedVisit DirectCandidate IntegralCurve Collision LocalObstruction
         Spread SpreadOrbit TrailingOrder TranslatedDivisionLift TriangleJets BlowupJet PlaneHilbert UnequalGrowth
         UniformStates UnitCompat UnitPlaces UnitCharts UnitCoordinates UnitSpecialization FiniteTypeUnits ValuationLimit
         ValuationToPencil VisitCurve CurveDetection NumericTest NumericFiniteness SectionGrowth VisitModel RationalCandidate
         FieldDescent Puncture ProperSections SingularMarks ChartCollision OpenCurveUnits SurfaceCollision ArithmeticOpen
         OrbitReduction GoodCycle Place WeightApprox WeightChart AffineAxes BinaryPullback BinaryCoprime
         DivisorChart ChartFractions DivisorRestriction ExceptionalConstruction FieldPartials ChartInjection FormDerivation DirectionNonzero
         ConeJacobian DirectionalTranslation FormReduction GradientIndependence HomogeneousPull LineSpecialization LinearApproximation PairColength
         PlaneCluster ClusterConditions ClusterSeries MonomialCluster PolynomialChain EulerDegree JacobianNumerator PowerRigidity
         PrimeSlope NefSeries PrimeGap PrimitiveReduction RationalWeight ResidueDirection SaturatedRestrict SeriesIndependent
         ShiftHomogeneous StrictJet StrictLift JetMinimal ColengthStep LiftEstimate OrderCost TerminalJacobian
         IndependentJacobian JacobianFormula PointTower CanonicalEstimate CoordinateTower SaturatedField InvariantRatio RationalPencil
         TowerColength TowerCoordinates TranslatedOrder ValuationPair ValuativeBezout ExcessInvariant EigenPencil WeightLocus
         WeightOpen WeightAction WeightPath WeightShear IntegralWeights RationalChamber WeightSpecialization PrimitiveDirection
         IrrationalEigen ExceptionalLocalization MonomialBranch TranslatedCharts PlaneMapAlternative TerminalJet WeightedRelation PencilInterpolation
         AlgebraicInterpolation PencilBounds PencilNorthcott Specializations SpecializedPolynomial SpecializedBounds RationalTests SpecializedRoots
         AlgebraicValues AlgebraicTests GeneratedTests TestExtension GeometricTests GeometricBounds GeneratedEquations IntegralRatios
         LocalBudgets LocalProjective LocalRoot LocalIntegral RatioEvaluation SectionHeight BackwardCost WittLift
         LiftedCycle ReductionSection StalkReturn RamifiedReturn StalkCandidate SmoothCycle CriticalCycle CriticalSpread
         BirationalNormal ContractedValue ContractedCurve Wandering LayerAvoidance Overlap PairDescent SparseRelation
         OrbitPairs Vertical AdmissibleImage LayerIntegral LayerCurve LayerCompactification LayerValues LogTarget
         ThinBoundary LogSurface LayerUnits RepeatedValues EscapingRatios FiniteRankObstruction ThinFibers UnitEvaluation
         UnitRigidity UnitDimension PrimeProducts PrimeBoundary FactorialBoundary IntegralFibers GeometricFinite BiratSupport
         BiratReduction BiratDescent ExtensionDim PlaneCoordinates PlaneDescent PolynomialBadDescent ProperFibreDescent RationalProductFibre
         SectionDynamics CanonicalEtale CanonicalOpen JacobianPrime SurfaceStatement DenseReturn CriticalDescent FiniteResiduePoints
         ArithmeticEmbedding SmoothResidue SmoothSpread ProjectiveSmoothSpread FibrationSpread SmoothFibrationSpread SmoothFibrationModel WanderingPrime
         CurveVertices BackwardGraph LatePrime CurveProjection GeometricFiberBound PrimeCurve PolarizedBranch OrderedEtale
         JacobianChain EulerOrder PullbackOrder VolumeDerivative ClosedCoordinates ContractedJacobian DvrBound BranchApproximation
         BranchPowerUnit EtaleStratum FactorBound JacobianMultiplicity CartierCurve PowerSubring ApproximateGenerator NearDivision
         PrimeEquation EffectiveQuotient JacobianSum HilbertSteps ProperCut CutGrowth PositiveCurve PullbackBig
         OrderedBig OrderedThreshold OrderedModels OrderedResolution OrderedComponents FiberPower OrderedCover OrderedGeneralType
         OrderedCurveBound CurvePositivity NumericFinitePull RatioPower RaySum TameDerivative SplittingJacobian SplittingSlope
         ComponentEtale CurveTuple SplittingFamily ThreeCurveCover TupleComponent UniformTuples GenericSheets GenericTuple
         SplitDegree CurveNormalization BranchFractions CurvePoleSaturation FlatCurveTarget GenericDegree BirationalImageDegree FlatProjection
         FullSplittingFamily NormalizedChain ChainExclusion CurveSectionDifference CurvePoleDimension PointDegree PointDerivative CanonicalFloor
         PrimeChainExclusion GeometricLayer SmoothCurveRecognition CubicSchemeSmooth SplitSectionsField SplitCoverImage SplitCoverComponents SplitComponentIso
         SplitCoverDistinctComponents SurfaceEquations TwoPlaces UnitRootLift PreparedParameter MonomialIndex TangentIndex BalancedIndex
         WittField WittBackward Postcritical BirationalDML CanonicalDML CriticalRational InvariantOpen LogObstruction
         FactorialDML PlaneDML PolynomialCandidate AffineLayerPrime AffineLayerBoundary AffineLayerVisits AffineTwoPlaces LayerIdealPull
         AffinePrimeChain PostcriticalField ProjectiveDML BiratStatement SmoothAll StableOpen WanderingDML PolarizedCandidate
         ZeroSamples GeometricSamples InterpolationCut PointSamples GeneratedLifts LayerSamples GeneratedSamples LayerDegreeGrowth
         IteratedBranch FieldIterate PrimeTransport GeneratedClosure BranchModel FiniteTranscendence GeometricBoundary BoundaryTransport
         MarkedModel NumberFieldBranch BranchBaseChange AlgebraicDescent PolarizedDML BranchConjugacy RationalVertices GeneralTypeBaseDML
         CurveGeneralTypeChange GeneratedAncestors SectionBranchBound StablePlaces BoundaryRepeat BoundaryPeriodWord NegativeOrbit NegativeDescentOrbit
         RepeatedResidue TwoHeightComparison CostNorthcott HeightRatioComparison AmpleGapBackward ReductionCycleHeight UnequalPolarizedVisits FiniteCurveProjection
         DominantMapFromCurve VertexLift BoundedAncestors GeneratedCurves AmpleGapAncestors AmpleGapCurves UniformPolarized GeneratedSurfaceChain
         SurfaceChainModel AmpleGapSurfaceChain ChainExclusionModel AmpleGapChainModel AmpleGapDML ChainExclusionDML UniformExtensions LocalColength
         FibreLength FibreComparison PrimeOrder BoxLength LengthTruncation SingleFibreLength BranchVanishing CurveGraphImage
         BranchDegree PlaceFibres BoundaryContact PlaceGrowth GapGrowth PlaceSubsequence SurfaceColength LengthDecay
         LengthGap ReturningIntersection InverseDepth PeriodicLength PeriodicDepth PrimeReturns DepthBlock FiniteExceptions
         BlockGrowth ThinRamification AlgebraicMultiplicity QuadraticSections PolarizedRank ExceptionalFibre CurveTrace TraceComparison
         PeriodicCurve PeriodicStops StoppedBlock ValuationIdeal LengthRigidity VerticalSquare WanderingMultiplicity RankOnePrime
         GeometricDescent AvoidanceDML ExceptionalCycles ExpandingDegree ExceptionalCurve FiniteExceptional AttractionLimit AttractionOrder
         DivisorUnit DivisorFrame AffineParameter FactorialFrame FixedExceptions FixedGerm FixedSupport FullZero
         InitialMonomial InvariantExtension GeometricSquare InvariantProjection ExceptionalChange CriticalProjection BranchOrderComparison FibrationLocalDegree
         FibrationFibres FibrationFibreDegree FibrationLiftRank FibrationDegreeProduct FibrewiseIsoCriterion GeometricPrime ParameterCancel ParameterOrder
         CubicOrigin ExactOrders CubicRange AsymmetricRange OrderComparison AttractionGrowth PicardExcision CyclicPicard
         PicardDecomposition BiratThreeUnits PlaneChart PlaneGeometry ChartFunctionField DirectOpen DivisorialEigen ExceptionalSeed
         HyperplaneDivision FormCommonZeros LineKernel LineParam LineRate LineThrough LineCoordinates LineEquation
         OpenCandidate PlanePicard PlaneMultiplier PlaneTower PlaneChange PlaneDegreeChange PlanePointDescent PlaneTowerMap
         PlaneBoundaryDescent PlaneUniformChain LayerVertices MarkedVertices PlaneMarkedLift PointedLinearAlgebra PointedProjectiveAction PointedProjectiveLine
         PrimeDescent PrimeIdealChange PrimeFibre IdealTransport PrimeRamification PrimeAscent AttractionChange DefectChange
         DefectPlaneChange ExtensionEquivalence AbsoluteDML ContractionVisits ContractionOpenTransfer GeneralTypeBaseChangeDML GeneralTypeBaseField LocalLengthChange
         PrimeGerm PrimeSupport ProjectiveLineDegree LineImageDegree LinearPencil DirectionCritical DirectionMap LineTower
         LineTowerOver LineTowerFinitelyGenerated PencilVanishing LineIncidence FullAttraction LineJets LinePlaces PencilDegreeMap
         DirectionDegree LineFibre LineEtaleIdeal LineGerm PointOrderStep PointOrderGrowth DownDegree ProductCriticalMap
         ProjectionForms IncidentOrder LinearSectionChange PencilGerm PencilVertex PointDirection RankOneDML ExceptionalObstruction
         RayCoordinates RayOrder ReturnAttraction PeriodicMaximum AttractionMultiplicity MaximalBranch AttractionDML SectionChart
         SectionObstruction ShortCycle StalkCoefficients BranchStalkFacts BranchMonomial BranchContacts BranchBalanced BranchTangent
         CenteredAxes GenericAxes AxisGeneration MovingIndex MovingBranch PlaneForms FormBaseFree SectionForms
         CenteredAction FormField StandardP1Cut SurjectiveFieldDML TangentNilpotence MaximalTangent MaximalFibre FixedStalk
         LineFullOrder MaximalCycle FullCycles StalkRank TangentKernel KernelHyperplane RadialOrder BinaryInitial
         RadialChainRule RadialProducts RadialQuotient RadialStable RadialPrime RadialPull TangentLine QuadraticPencil
         RadialCoprime RadialParameters TransversalLine PencilOpen PuncturedPlane PencilProjection ProjectionExists ProjectiveExt
         PairEtale PairDivisor PairDegree ProjectionDynamics PencilBase DirectionCardinality DistinctSpecialization ExtendProjection
         HorizontalDegree LinesInClosed OrderedDirections BaseTrace PencilSingleton ProjectionFibre HorizontalMap CurveMapCanonical
         InvariantDirections ExceptionalDirections PencilCount ProjectionJet RadialDerivation RadialPreimage PencilFrame MovingKernel
         RadialFactors RadialTarget RadialCritical RaySimple PencilOrder RayPullBound SecantDegree SectionCurve
         PowerSupport CommonPlaneFinite InvariantCurvePower PlaneEigenInput ParameterBase ParameterForms NormalizedIdentity PrimitiveTriple
         ReducedPencil PencilIdentity PrimitivePullback InvariantDirection PrimeGradient SplitDirections StalkCoordinates StalkCost
         ShortSection SmallFibreSection StalkFraction SubstInjective DirectionTransport PrimeDegreeBound FourFactors TraceExclusion
         FibrationSpecialization FibrationTrace FibrationSeparation NumericChainRelation PencilTrace PencilSeparate PencilExclusion PencilUniform
         UnequalOrbitGeometry IrredGenericHeight UnequalRationalOrbit PeriodicCurveVisits PeriodicProductVisits SwapProductVisits UnequalProductRational UnitWeight
         PlaneObstruction PlaneChainFailure PlaneField PlaneAvoidance PlaneWandering PlaneWitness PlaneClosed PlaneReduction
         PlanePower PlaneAttraction PlaneMaximalPoint ClosedAttraction PlanePencilReduction QuadraticObstruction RateCriterion ValuationCentre
         DivisorialRigidity ChartDominance ChartCriterion ExceptionalInjection FiniteChartTest VectorCenter LinearFlow LinearRows
         VectorGerm ConstantDirection PlaneDirections LinearTransport ConicBasis ConicNormal ConicRank ConicTransport
         DirectionBracket ExtremeKernel GeneralizedDirections LeftEigenform LinearIterates LinearPatch PlaneOrbitLift PolynomialWeights
         RegularPolynomial SegreForms SegreCover SegreDiagonal SegreResultant SegreScale SegreFactors SegreObstruction
         SingleWeight SpectrumTransport ShiftDirection ExtremeWeight SpectralPower VerticalFibre VerticalOrbit VerticalRamification
         VerticalCritical PencilBranch ChainDefect FullOrderDML DefectAscent FullPlaneCriterion PencilResidual QuadraticField
         PlaneOrderUniform LinearObstruction NormalizedTransport DivisorialPencil PencilIterates PlaneReturnObstruction EigenObstruction FullChart
         ChartReturn PlaneChartObstruction InvariantPrimeReturn PrimePullbackOrder GeneralMovingPrime GeneralPrimeIso NegativeStep PlanePrimeForm
         AffineLiftOrbit ReducedPrimeForm PrimePowerIdentity CriticalSquareFactor MovingSupport WanderingDeterminant InvariantLowDegree PlaneThreeCases
         ClosedPrimeFailure ConicExclusion DirectMarked InvariantFactors InvariantOpenChain LinePowerForm AffineLineReduction DescendLinearFailure
         FiniteCoefficients LineKernelPower ExcessOnLine LineIdealBound LineRamification LineFullCycle LinePairGerms FullTransverse
         MovingBoundaryPower NonlinearLayer PeriodicCentres LineChainObstruction BoundaryCycles ExcessChange LinePointLength LineExcessDescent
         LineField LineAttraction PlaneDichotomy RayFactorisation PullRayList RayCancellation MovingTransverse RayPairOrder
         RayDegree RayExcess RayGapStep HighRay TwoPrimeBound ReturningLines PlaneAlternatives MarkedWitness
         MaxRayGap ExcludeFullCentre PlaneMarkedAlternatives ReturnDefect ReturnTransport LineStrictDescent LineReturnDML StrictCycles
         TransverseBound AllTransverse DegreeMultiplicity AdjacentContacts SharpContact TwoLineOrder StrictDirections ReturningLineDML
         PlaneStrictAlternatives StrictMultiplicity BranchResidue BranchValueStep ZeroDirection ResidueCycle ContactMinimum CurveExceptions
         CurveRamificationOrder FibrationExceptions CanonicalCurveEtale FibrationSmallBranch FiniteFlatDegreeComposition GeneratedFibrationDML MovingCoefficients MovingContact
         MovingMultiplicity MovingScale ProductCoverDegree StableCentres SwapStep ThreeFibres TransverseChange TransverseCoefficients
         TwoBoundaries SwapPlaces TwoMultiplicity SwapExclusion TwoChainBound VerticalWeight SmoothFibrationExclusion VerticalCut
         SmoothFibreData FibrationBaseFactor CurveSection FibrewiseIsoCurve GenericCurveSection P1VerticalCut NumericFibrationExclusion P1Polarization
         NonPCFFibrationDML VerticalPicard WeightedTransfer MovingWeighted WeightedStep WeightedContact ZeroCycleChange BoundaryFrame
         CriticalInteger FrameIndependence CriticalNormalization FrameOrder FrameTransport MovingFibre OriginalBoundary BoundaryObstructionChange
         PrescribedLines FailingExtension BoundaryCriterion BoundaryArithmetic AlternatingArithmetic AlternatingPolynomial AlternatingDependence LineCycleCap
         PermutationChange TwoLineExclusion QuadraticPair UniqueReturningPrime QuadraticReturning QuadraticBoundary WeightedOrder GeometricQuadratic
         AxisPath AxisRay ResidueNoncancel SingletonGeometry CrossingFibre FullCycleOrder NoTripleCross SingleLineExists
         SlowAttraction TransverseLinear MovingParameters AsymmetricPull AsymmetricExclusion MovingParameterUnit RayOrderStep TransverseTwo
         TriangleCover TriangleOrder OrbitPairGeometry QuadraticAlignment QuadraticOriginal QuadraticUniform WeightedChartValues AxisTransverse
         InvariantLineChart QuadraticEigenvaluation OriginalMarkedChain BoundaryLabels MarkedRamification MovingBranchValue MovingFrames MovingResidueBound
         MovingResidueTransport MovingWeightedChain FullPlaceBound SystemLabels TwoLabelArithmetic LabelConjugacy MovingResidues MovingResidueCycle
         MovingMultiplicityStrict MovingDegreeStrict StrictMovingResidue BoundarySystem SystemArithmetic SystemBaseChange SystemIndependence SystemObstruction
         SystemCriterion SystemOrder QuadraticSystemArithmetic QuadraticResidueTest GeometricResidueArithmetic PrimeIntersectionSign ContractReturn BiratPicardInjective
         ContractionPicard BiratOneStep GenericFibreFrames NegativePolarization NegativeUnique NegativePrimeOrbit InvariantPrimeClosure NegativeCurvePeriod
         NegativeContraction PolarizedContraction ContractionMargin DescendedPositivity DescendedMargin NegativeSectionDegree NegativeFibreDegree PCFSurfaceDML
         FormalBallDML PlaneUniformityDML RelativeGenericPicard GenericSectionCut GenericSectionGenerator SectionP1Comparison PointedRelativePicard SurfaceIntersection
         SurfaceIntersectionPairing EffectivePrimePresentation AmpleIntersection IntersectionDifference IntersectionSectionFormula CompleteIntersection FlatCut BertiniIntersection
         CurveDegreeFieldChange IntersectionProjection FibrationActualDegree IntersectionProjectionFormula FiniteSurfaceProjection IterateDynamicalDegree ReducedCartierPrime ReducedCartierPresentation
         RelativePicard FibreNumericalClass FibreDegreeFactor P1CyclicChart P1DegreeLineIso PointedRelativePicardCyclic PolarizedFibrationDegrees FibrationHeight
         CartierCriterion BlowupClasses CanonicalLiftTrace NonPCFAutoDegree PartialFibersLowFunction PartialFibersMonodromy PrimeSelfProjection RelativeCanonicalFibre
         P1SquareMap LineTowerPolarized LineDynamicSquare LinePolarizedDescent P1CanonicalDegree P1DegreeOneIso P1FieldChange P1FieldChangeDegree
         P1GeometricIntegral PointedP1MapIso RelativeCanonicalIntersection RelativeNumericalSpan FibreIntersectionDegree CurveMapDegreeScaling NegativeSectionPolarized NumericCurvePull
         BoundedFamily BoundedFamilyMain BFM_CurveVanish BFM_CurveVanish2 BFM_P1Vanish BoundedFamilyClosure HodgeIndex BiratTheorem
         BiratMorphismDML NumericPullbackScaling NumericIterateDegrees OpenSurfaceReduction OrderedBigNumeric OrderedModelsNumeric PeriodicCurveNumeric PeriodicStopsNumeric
         RelativeNumericTwist RelativeNumericalBasis RelativeCanonicalNumerics RelativeFactor RelativePicardP1 HorizontalPositive NegativeSectionP1 NegativeRuling
         NegativeRulingPolarized NegativeSectionNumeric RelativeSectionDerivative RuledFibreDegreeOne SectionDerivativeGenerator SectionEquationBasis PrimeSectionEquationBasis RelativeVolumeLeibniz
         RelativeSectionGluing PrimeSectionAdjunction SectionAdjunctionIntersection RelativeAnticanonical SplitDegreeNumeric ChainExclusionNumeric PrimeChainExclusionNumeric SurfaceBignessHeight
         OrderedPreimagesRamification SplittingCoverGeneralType TameLiftDML TameLiftLocal TameLiftBall FormalBallDML2 FormalBallEvalDML CurveChainReductionDML
         FormalBallDeepDML CurveTargetsDML ThreeSectionsMap RelativeProductChange FiniteCurveReducedChange RuledFibreChange RuledGenericSquare SectionBaseChangeSquare
         SectionFibreMapIso SectionPairIntersection SectionProductFibreIso SectionProductNonnegative SectionSelfFieldChange SplitCurveCover SplitCurveCoverComponents ThreeSectionsProductIso
         FibreIsoBaseIso SectionMapConstant ThreeSectionsTrivialization ProductSectionClass ProductMapSplit ProductAmple SectionConstantsDistinct TwoLabelDependence
         ValuationTreeSkew ValuationTreeCoords ValuationTreeOrbit ValuationTreeEigen VerticalCriticalFibre PCFVerticalPrime PCFNegativeBranch GeneratedPCFNegativeDML
         ProductFibrePrime ProductPrimeOrbit CurveGeneratedDegree GeometricCurveAmpleness GeometricCurveDegrees CurveHeightSteps CurveHeightRatio ChoosingReductionCycle
         ExpandHeight ExpandingRationalBridge ExpandingRationalDML ExpandingHeightChain ExpandingBridgeClose ProductAmpleGap ProductDegreeScaling EqualProductNoChain
         ProductFieldDML ProductPCF ProductPCFCriterion RapidDML RelativeAmpleGap RelativeTwistClass RulingVerticalFactor UnequalDegreeVisits
         UnequalDegreeRationalOrbit UnequalDegreeProductRational CurveDegreeBaseMap UnequalDegreeProductBaseChange UnequalDegreeProductScheme UnequalDegreeProductTower UnequalDegreeProductField FiniteGroupKernel
         GeomIntegralDescent FieldAmalgam GeomFieldDescent GeomIntegralFieldReflection GeomSourceIso GeomIntegralSquare IsogenyDominatesDivision GoodIsogenyDivision
         FiniteEtaleCoverLift MinimalSurfaceReduction ProperGroupPointed ProperGroupTranslation SchemeEtaleCoverLift GeneralSchemeEtaleLift SchemeEtaleCoverMaps SchemeEtaleCoverOver
         IsoSchemeEtaleCoverLift SmoothPairModel ProductModelSquare P1ProductFieldChange P1ProductFieldLine ProductGeometricIntegral P1ProductFieldDegree CurveP1JointStage
         CurveP1EtaleModel ProductModelDynamics EtaleP1ProductFG P1PairFieldChange P1ProductBaseMapDML EtaleP1ProductField EqualP1ProductModelDML P1ProductNonPCF
         P1PairSchemeFG P1PairBaseMapDML P1PairFieldFG SmoothProjectiveSurfaceDML UnequalDegreeProductAll UnequalDegreeProductSymmetric EllipticProductCoverDML EllipticProductCoverDegrees
         EtaleP1ProductAll P1PairFieldAll WanderingMultiplicityNumeric FibrationSmallBranchNumeric GeneratedNegativeNumericDML GeneratedNegativeRulingDML NegativeRulingNumericField ZeroIntersectionDML
         RelativeXiNef RelativeCanonicalCoordinates RelativeCanonicalAction RelativeCanonicalFiniteDML EllipticRuledFiniteDML RelativeCriticalCanonical RuledNumericalPolarization RuledPCFFiniteZero
         RuledPolarization RuledPolarizationCanonical RuledP1NonPCF RuledPullCoordinates ZeroCanonicalDisjoint ZeroCanonicalHorizontal NegativeHorizontal ZeroCanonicalCover
         RuledCoverSections NegativeSectionRecognition NegativeSectionUnique NegativePrimeRulingDML NegativeSectionAffineComplement ProductMissingSection RuledCoverEtale RulingTwoIterates
         ThreeZeroPrimes ZeroCanonicalEtale ZeroCanonicalTrivialization RuledMapLift EtaleCoverCanonical EllipticRuledCoverMap EllipticRuledLiftDML EllipticRuledUnequalLift
         EtaleP1CoverIso RuledProductOfIsoCover RuledProductFieldDML RuledP1InfiniteZero RuledP1Alternative SkewLinearDML EqualDegreeDML QuasiProjectiveSurfaceDML
         RationalSurfaceDML TrivialCoverRefinement GroupCoverRefinedLift GroupRuledCoverDML Check RuledSurfaceReduction NegativeSectionDML FullPaperDML
         AllSevenTheorems
)

# Pre-flight completeness check: every listed module MUST have its .lean file present,
# no duplicate entries, and EVERY atg/*.lean file on disk MUST be included in modules[].
dup_mods=$(printf '%s\n' "${modules[@]}" | sort | uniq -d)
if [[ -n "$dup_mods" ]]; then
    echo "ERROR: duplicate module(s) in verify_all.sh list: $dup_mods" >&2
    exit 1
fi
for m in "${modules[@]}"; do
    path=$(printf '%s' "$m" | tr '.' '/')
    if [[ ! -f "$path.lean" ]]; then
        echo "ERROR: listed module missing .lean file on disk: $path.lean (module $m)" >&2
        exit 1
    fi
done
listed_mods=$(printf '%s\n' "${modules[@]}" | sort)
for src in "$here"/*.lean; do
    base=$(basename "$src" .lean)
    if ! grep -Fxq "$base" <<< "$listed_mods"; then
        echo "ERROR: atg/$base.lean exists on disk but is omitted from verify_all.sh modules list" >&2
        exit 1
    fi
done
echo "Pre-flight check passed: ${#modules[@]} modules present (0 missing, 0 omitted atg/*.lean, 0 duplicates)."

for m in "${modules[@]}"; do
    path=$(printf '%s' "$m" | tr '.' '/')
    lean -DwarningAsError=true -o "$path.olean" "$path.lean"
    echo "built $m"
done

# Axiom audit for legacy Check.lean (all original DML theorems).
lean -DwarningAsError=true Check.lean > "$out/check_axioms.log" 2>&1
raw=$(cat "$out/check_axioms.log")
report=$(awk '/^ / {line = line $0; next} NR > 1 {print line} {line=$0} END {print line}' <<< "$raw")
printf '%s\n' "$report"
if grep -Ev "^'[^']+' (does not depend on any axioms|depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\])$" <<< "$report"; then
    echo "ERROR: unexpected axiom in Check.lean" >&2
    exit 1
fi
test "$(grep -c 'axioms' <<< "$report")" = "$(grep -c '^#print axioms' Check.lean)"

# Axiom audit for unified AllSevenTheorems (all 19 exported theorems + key fix theorems).
cat > AuditAllSeven.lean << 'AUDIT_EOF'
import AllSevenTheorems

-- All 19 exported theorems of DML.AllSevenTheorems
#print axioms DML.AllSevenTheorems.all_theorem_1_1
#print axioms DML.AllSevenTheorems.all_theorem_1_1_of_sharpBridges
#print axioms DML.AllSevenTheorems.all_theorem_1_2
#print axioms DML.AllSevenTheorems.all_theorem_1_3
#print axioms DML.AllSevenTheorems.all_theorem_1_3_all_cases
#print axioms DML.AllSevenTheorems.all_section16_lem_action
#print axioms DML.AllSevenTheorems.all_section16_th_rat_part3
#print axioms DML.AllSevenTheorems.all_theorem_1_4
#print axioms DML.AllSevenTheorems.all_theorem_1_4_surjective
#print axioms DML.AllSevenTheorems.all_corollary_pcfall
#print axioms DML.AllSevenTheorems.all_corollary_pcfall_surjective
#print axioms DML.AllSevenTheorems.all_theorem_1_5
#print axioms DML.AllSevenTheorems.all_theorem_1_5_uniformity_of_fj
#print axioms DML.AllSevenTheorems.all_theorem_1_6
#print axioms DML.AllSevenTheorems.all_theorem_1_7
#print axioms DML.AllSevenTheorems.all_theorem_1_7_smooth_pcf_polarized
#print axioms DML.AllSevenTheorems.all_theorem_1_7_dim_le_one
#print axioms DML.AllSevenTheorems.all_theorem_1_7_smooth_pcf_polarized_dim_le_two
#print axioms DML.AllSevenTheorems.all_seven_theorems_unconditional_summary

-- Key rev2 sanity & fix theorems (Bugs 1-4 + SharpLocalReturnInput)
#print axioms DML.RapidDML.graphResolution_of_proper_dom_involution
#print axioms DML.ExpandingRational.exists_dominantRationalSurfaceMap_of_proper_dom_involution
#print axioms DML.FullPaper.isProjective_sp_of_isFinite
#print axioms DML.FullPaper.smooth_spMap_of_finiteField
#print axioms DML.FullPaper.one_lt_coverDegree_of_extension
#print axioms DML.FullPaper.fieldDML_of_rationalExtension
#print axioms DML.FullPaper.fieldDML_of_regular_compactification_extension
#print axioms DML.FullPaper.fieldDML_of_rationalExtension_lam_ge_delta
#print axioms DML.FullPaper.fieldDML_of_rationalExtension_lam_lt_delta_of_expanding
#print axioms DML.FullPaper.paper_theorem_1_1
#print axioms DML.FullPaper.paper_theorem_1_2
#print axioms DML.FullPaper.paper_all_unconditional_summary
#print axioms DML.EqualDegree.equal_degree_prop_nongt
#print axioms DML.EqualDegree.equal_degree_jordan_from_nongt
#print axioms DML.EqualDegree.equal_degree_prop_nongt_generalType_signature
#print axioms DML.RationalSurface.rationalFieldDML_id_no_counterexample
#print axioms DML.RationalSurface.linear_growth_not_isBoundedOrQuadraticGrowth
#print axioms DML.RationalSurface.theorem_1_3_case_exhaustion
#print axioms DML.Ruled.ruled_no_negative_dml
#print axioms DML.CurveTargets.char0_to_formalBall_impossible
#print axioms DML.CurveTargets.integralModel_formalBall_nonvacuous
#print axioms DML.CurveTargets.integralModel_disc_nonvacuous
#print axioms DML.CurveTargets.visits_of_dense_of_arithmeticReduction
#print axioms DML.CurveTargets.curve_targets_normal_schemeDML_of_inputs
#print axioms DML.ExpandingBridgeClose.SharpLocalReturnInput.discharged_false
AUDIT_EOF

lean -DwarningAsError=true AuditAllSeven.lean > "$out/all7_axioms.log" 2>&1
raw7=$(cat "$out/all7_axioms.log")
report7=$(awk '/^ / {line = line $0; next} NR > 1 {print line} {line=$0} END {print line}' <<< "$raw7")
printf '%s\n' "$report7"
if grep -Ev "^'[^']+' (does not depend on any axioms|depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\])$" <<< "$report7"; then
    echo "ERROR: unexpected axiom in AllSevenTheorems" >&2
    exit 1
fi
test "$(grep -c 'axioms' <<< "$report7")" = "$(grep -c '^#print axioms' AuditAllSeven.lean)"

# Kernel replay verification via leanchecker on ALL ${#modules[@]} modules (including Rapid, OrderedPreimagesRamification, SplittingCoverGeneralType, ValuationToPencil, FullPaperDML, and AllSevenTheorems).
for m in "${modules[@]}"; do
    leanchecker -v "$m" > "$out/lc_${m}.log" 2>&1
    echo "PASS $m"
done
echo "ALL ${#modules[@]} MODULES BUILT, AXIOM-AUDITED, AND LEANCHECKER-VERIFIED."
