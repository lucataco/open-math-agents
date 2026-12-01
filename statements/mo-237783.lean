import Mathlib

/-!
# For $P$ $\mathbb{Z}G$-projective, $\mathbb{Q}\otimes P$ is $\mathbb{Q}G$-free

Source: https://mathoverflow.net/questions/237783
Credit: @lucataco

The question asks for a proof of a theorem of Swan (Projective modules over finite groups,
Bull. Amer. Math. Soc. 65 (1959), Theorem 3), which it quotes as follows:
if `G` is a finite group and `P` a finitely generated projective `ℤG`-module, then
`ℚ ⊗_ℤ P` is a free `ℚG`-module. The asker adds that the cited paper only says that this can
be proved by computing the character of `G` on `ℚ ⊗_ℤ P`, and that he does not see how the hint
shows freeness.

Status on the page: the question has no answer. A comment by Chris Wuthrich points out that
the claim is also exercise 16.4 in Serre's book on linear representations of finite groups, and
a comment by Geoff Robinson sketches an argument (tensor with the `p`-adic integers, so that
the character vanishes on elements of order divisible by `p`; then the character is a multiple
of the regular character and Maschke's theorem gives freeness).

What `main` states: for every finite group `G` and every module `P` over the integral group
ring `MonoidAlgebra ℤ G` that is finitely generated and projective over that ring, the
`MonoidAlgebra ℚ G`-module `ℚ ⊗[ℤ] P` is free.

Encoding choices.
* `ℤG` and `ℚG` are Mathlib's `MonoidAlgebra ℤ G` and `MonoidAlgebra ℚ G`; modules are left
  modules, and finitely generated, projective and free are Mathlib's `Module.Finite`,
  `Module.Projective` and `Module.Free`.
* The `ℚG`-module structure on `ℚ ⊗[ℤ] P` is the usual one, in which a group element `g` acts
  by `q ⊗ p ↦ q ⊗ (g • p)`. It is encoded by the representation `ratRep G P` of `G` on the
  rational vector space `ℚ ⊗[ℤ] P` (the base change to `ℚ` of the additive map `p ↦ g • p`),
  and Mathlib's `Representation.asModule`, which is the same vector space regarded as a module
  over `MonoidAlgebra ℚ G`.
* The tensor product is over `ℤ`, for the unique `ℤ`-module structure of the abelian group `P`.

Nothing in the question is left out: the statement is the quoted theorem in full generality
(any finite group, any finitely generated projective module, no bound on the rank).
-/

namespace OMA.S_mo_237783

open scoped TensorProduct

universe u v

/-- The rational representation of `G` on `ℚ ⊗[ℤ] P` attached to a `ℤG`-module `P`:
the element `g` acts as the base change to `ℚ` of the additive map `p ↦ g • p`, that is,
by `q ⊗ p ↦ q ⊗ (g • p)`. -/
noncomputable def ratRep (G : Type u) [Group G] (P : Type v) [AddCommGroup P]
    [Module (MonoidAlgebra ℤ G) P] : Representation ℚ G (ℚ ⊗[ℤ] P) where
  toFun g := (DistribSMul.toLinearMap ℤ P (MonoidAlgebra.of ℤ G g)).baseChange ℚ
  map_one' := by
    rw [map_one]
    ext p
    simp
  map_mul' g h := by
    ext p
    simp [← mul_smul, MonoidAlgebra.single_mul_single]

theorem main : ∀ (G : Type u) [Group G] [Finite G] (P : Type v) [AddCommGroup P]
    [Module (MonoidAlgebra ℤ G) P] [Module.Finite (MonoidAlgebra ℤ G) P]
    [Module.Projective (MonoidAlgebra ℤ G) P],
    Module.Free (MonoidAlgebra ℚ G) (ratRep G P).asModule := by
  sorry

end OMA.S_mo_237783
