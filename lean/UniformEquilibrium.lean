import UniformEquilibrium.OnePlan
import UniformEquilibrium.RestrictedRows
import UniformEquilibrium.Isolation
import UniformEquilibrium.Detection
import UniformEquilibrium.Correction
import UniformEquilibrium.Gluing
import UniformEquilibrium.Foundation
import UniformEquilibrium.OccupationSafe
import UniformEquilibrium.Landscape
import UniformEquilibrium.NestedSeed
import UniformEquilibrium.Rectangles
import UniformEquilibrium.NestedRatio
import UniformEquilibrium.TopGuardianOccupation
import UniformEquilibrium.TopGuardianController
import UniformEquilibrium.TopGuardianOther
import UniformEquilibrium.AllocationSwitch
import UniformEquilibrium.AllocationTransient
import UniformEquilibrium.AllocationLevels
import UniformEquilibrium.MorseWeights
import UniformEquilibrium.BranchExcludes

import UniformEquilibrium.Existence

/-! Uniform equilibrium in finite stochastic games.
The endpoint is UE.main. UE.Game.uniform_equilibrium spells out
the common profile, cutoffs, payoff approximation and deviations. -/

#check UE.Game.Target
#print axioms UE.Game.stream_bound
#print axioms UE.abel
#print axioms UE.Game.uniform_iff_statewise
#print axioms UE.Game.onePlan
#print axioms UE.Switching.Data.binary
#print axioms UE.Switching.System.select
#print axioms UE.Switching.Row.retained
#print axioms UE.ExitRatio.uniform_ratio
#print axioms UE.ExitRatio.conditional_gap
#print axioms UE.Detection.Tree.identification
#print axioms UE.Detection.Tree.stage_selector
#print axioms UE.Correction.Kernel.conditional_ic
#print axioms UE.Correction.Kernel.second_moment
#print axioms UE.Correction.directional
#print axioms UE.RareGroups.product_loss
#print axioms UE.Isolation.Model.neighborhood
#print axioms UE.Isolation.Model.isolation
#print axioms UE.Witness.uniform
#print axioms UE.Witness.mixtures
#print axioms UE.Witness.transfer
#print axioms UE.Witness.omitted_target
#print axioms UE.Discounted.value_polynomial
#print axioms UE.Discounted.value_boundedVariation
#print axioms UE.Discounted.punishment
#print axioms UE.Discounted.punishment_both
#print axioms UE.Game.stage_tree
#print axioms UE.Game.offer_join
#print axioms UE.Game.cost_gap
#print axioms UE.Game.Feasible.shifted_cost
#print axioms UE.Game.potentials
#print axioms UE.Game.foundation
#print axioms UE.Game.occupation_statewise
#print axioms UE.Game.Occupation.menu_statewise
#print axioms UE.Game.Occupation.SafeOccupation.implementation
#print axioms UE.Game.Occupation.SafeOccupation.statewise
#print axioms UE.Game.Data.Inputs.feasible
#print axioms UE.Game.Potential.closed
#print axioms UE.Game.Potential.common
#print axioms UE.Morse.exists_generic
#print axioms UE.Game.landscape
#print axioms UE.Game.MinimalExit.direction
#print axioms UE.Game.Block.excludes
#print axioms UE.Game.Block.rectangles
#print axioms UE.Game.Block.branches
#print axioms UE.Game.Block.representatives
#print axioms UE.Morse.Generic.finite_heights
#print axioms UE.Morse.Generic.classify
#print axioms UE.Morse.Generic.regular_continuation
#print axioms UE.Morse.Minima.contact
#print axioms UE.Morse.Facing.weights_le_deriv
#print axioms UE.Index.ind_all
#print axioms UE.Index.ind_union
#print axioms UE.Index.ind_constant
#print axioms UE.Index.rectangle_index
#print axioms UE.Index.product_formula
#print axioms UE.Index.robust
#print axioms UE.Game.Data.Tuple.regular
#print axioms UE.Game.Pending.transient
#print axioms UE.Game.Block.binary
#print axioms UE.Game.Top.minimal_coalition
#print axioms UE.Game.Top.tilt_bound
#print axioms UE.Game.Top.Tests.solved
#print axioms UE.Game.Guardian.statewise
#print axioms UE.Game.Guardian.controller_contact
#print axioms UE.Game.Guardian.noncontroller_contact
#print axioms UE.Game.Nested.uniform_probe
#print axioms UE.Game.Nested.bottom_ratio
#print axioms UE.Game.Nested.Scheme.Cut.transfer
#print axioms UE.Game.Nested.Scheme.Reduced.complete
#print axioms UE.Game.Nested.File.Frame.normalize
#print axioms UE.Game.Nested.File.Position.local_index
#print axioms UE.Game.Nested.File.Position.matching
#print axioms UE.Game.Nested.File.Travel.forward
#print axioms UE.Game.Nested.File.ascent
#print axioms UE.Game.Phase.Birth.upper
#print axioms UE.Game.Nested.HasIncoming.count
#print axioms UE.Game.Guardian.arrivals
#print axioms UE.Game.Nested.Sources.solved
#print axioms UE.Game.Nested.sources
#print axioms UE.Game.uniform_exists
#print axioms UE.Game.uniform_profile
#print axioms UE.Game.articleTarget
#print axioms UE.Game.uniform_equilibrium
#print axioms UE.main
