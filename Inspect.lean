import V34

/-!
Selected definitions for comparison with the manuscript.
The proofs are in V34.lean. Run this file after the verification script.
-/

set_option pp.funBinderTypes true

#print Review.D
#print Review.Torus
#print Review.hardy
#print Review.harmonic
#print V34.harmonicTwo
#print Review.productSpace
#check V34.main_embedding
#check V34.weak_factorization

#print Review.analytic
#print Review.value
#check Review.two
#check Review.agreement
#print Bidisc.Analytic.H2sub
#print Bidisc.Analytic.polynomial
#check Bidisc.Analytic.finite_basis
#check Bidisc.Analytic.finite_dense
#print Bidisc.Analytic.finitePoly
#print Bidisc.Analytic.onT
#print Bidisc.Merged.HankelBound
#check Bidisc.Merged.nehari_projection

#print Bidisc.Merged.inArc
#print Bidisc.Merged.inSquare
#print Bidisc.Merged.carlesonTent
#print Bidisc.Merged.poisson
#check Bidisc.Merged.poisson_kernel_eq
#check Bidisc.Merged.poisson_extension
#print Bidisc.Merged.realMixed
#print Bidisc.Merged.mixedGradientSq
#print Bidisc.Merged.gradientEnergy
#print Bidisc.Merged.GradientBMO
#check Bidisc.Merged.gradientEnergy_eq
#check Bidisc.Merged.hankel_not_bmo

#print Quilt.paths
#print Quilt.rank
#print Quilt.leaf
#print Quilt.side
#print Quilt.box
#print Quilt.cells
#print Quilt.area
#print Quilt.diracFamily
#print Bidisc.Sampling.center
#print Bidisc.Sampling.radius
#print Bidisc.Sampling.sample
#check Quilt.dyadic_box
#check Quilt.packed_iff_boxes
#check V34.dyadic_family

#print Bidisc.Angles.strips
#print Bidisc.Angles.B
#print Bidisc.Angles.K
#print Bidisc.Merged.rectangularSum
#check Bidisc.Merged.strip_limsup
#check Bidisc.Merged.boundary_square
#print Quilt.chosen
#check Quilt.selected_pack
#check Quilt.selected_union
#print Bidisc.General.Family
#print Bidisc.Sampling.atShrink
#print Bidisc.Sampling.shrink
#check Bidisc.Sampling.tree_estimate
