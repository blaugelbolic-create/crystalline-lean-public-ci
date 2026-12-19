import AuditV018.V018ZeroCost

/- Source-specific reduction for the untwisted comparison map.
The nonvanishing and rapid decay arguments follow ComparisonForms.lean
at lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207 (Apache-2.0).
Transport is an obligation, not an instance. -/
noncomputable section
open Module Space LevelPlaces.LevelForm Finset ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory LinearMap
  Fintype LevelPlaces AuxPair Representation V017 V018
namespace V019
variable {P} (D : Data P) (j : D.LiftIndex)
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000

abbrev H := D.goodForms (D.spaceW j)
abbrev W := _root_.G D.E (D.signsW j)
def weight (i : MemberIndex j) := conj (glueLattice j 1 i).1.weilScalar
def small (z : Tables j) (i : MemberIndex j) := tableTheta j (fun c ↦ z (i,c))
def kernel (x : H D j) (z : Tables j) (i : MemberIndex j) (g : W D j) :=
  conj (x.1.1 g * D.fNatural j i g) * small D j z i g

def act (u : D.G) (x : H D j) : H D j := by
  refine ⟨D.principalRep (D.spaceW j) u x.val, ?_⟩
  obtain ⟨z,hz⟩ := x.property
  refine ⟨D.principalRep (D.spaceW j) u z, ?_⟩
  change sourceLabelOp D j D.e₀ z = x.val at hz
  rw [← hz]
  change sourceLabelOp D j D.e₀ (D.principalRep (D.spaceW j) u z) =
    D.principalRep (D.spaceW j) u (sourceLabelOp D j D.e₀ z)
  have he := D.isCentralProj_e₀.2.commute (MonoidAlgebra.of ℂ D.G u)
  have eq := congrArg (D.principalRep (D.spaceW j)).asAlgebraHom he.eq
  rw [map_mul,map_mul,asAlgebraHom_of] at eq
  exact DFunLike.congr_fun eq.symm z

def actionEquiv (u : D.G) : H D j ≃ H D j where
  toFun := act D j u
  invFun := act D j u⁻¹
  left_inv x := by
    apply Subtype.ext
    change D.principalRep (D.spaceW j) u⁻¹ (D.principalRep (D.spaceW j) u x.val) = x.val
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  right_inv x := by
    apply Subtype.ext
    change D.principalRep (D.spaceW j) u (D.principalRep (D.spaceW j) u⁻¹ x.val) = x.val
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

def translate (u : D.G) : W D j := (1, (liftResidue (w := D.chosen) u).1)

/-- All indices, phases and maps refer to one lift of one group element.
No multiplicative choice across group elements is needed. -/
structure Transport (u : D.G) where
  V : Tables j ≃ Tables j
  p : Equiv.Perm (MemberIndex j)
  a : MemberIndex j → ℂ
  b : MemberIndex j → ℂ
  bigEq : ∀ i g, D.fNatural j i g = a i * D.fNatural j (p i) (g * translate D j u)
  smallEq : ∀ z i g, small D j (V z) i g = b i * small D j z (p i) (g * translate D j u)
  balance : ∀ i, weight D j i * conj (a i) * b i = weight D j (p i)
  gram : ∀ (z w : Tables j) i,
    ∑ c : D.SmallClasses, inner ℂ (V z (i,c)) (V w (i,c)) =
    ∑ c : D.SmallClasses, inner ℂ (z (p i,c)) (w (p i,c))

abbrev Transport.U {D : Data P} {j : D.LiftIndex} {u : D.G} (_ : Transport D j u) :=
  actionEquiv D j u

lemma Transport.action {D : Data P} {j : D.LiftIndex} {u : D.G} (T : Transport D j u)
    (x : H D j) : (T.U x).val = D.principalRep (D.spaceW j) u x.val := rfl

lemma Transport.right {D : Data P} {j : D.LiftIndex} {u : D.G} (T : Transport D j u)
    (x : H D j) (g : W D j) : (T.U x).1.1 g = x.1.1 (g * translate D j u) := rfl

lemma shift (x : H D j) (z : Tables j) (i : MemberIndex j) (k : W D j) :
    (∫ g, kernel D j x z i (g * k) ∂(D.spaceW j).quotMeasure) =
      ∫ g, kernel D j x z i g ∂(D.spaceW j).quotMeasure := by
  have t (c : D.SmallClasses) := star_mul' (_ * D.fNatural j i) _ ▸ star_mem_rapidOfLevel
    (mul_modKernel_mem_rapidOfLevel (T := stdSpace _ D.SmallIndex) (a := (untwistedAuxPair j).a)
    D.ideal_untwistedModulus_eq_span (hb := hasWeight_upsilonU1_zpow (D.m / 2 - j))
    (mul_fNatural_mem_rapidOfLevel_and_hol x i).1 (Pi.single (inclMatrix _ inl) 1)
    (letterPoly (D.signsW j) (untwistedAuxPair j).ord (-1)
      (untwistedAuxPair j).colsMinus (star (z (i,c)))) (1, c.out))
  have r : kernel D j x z i ∈ rapidOfLevel (D.spaceW j) (D.piGBar ^ 2) := by
    convert sum_mem (t := Finset.univ) (fun c _ ↦ t c) using 1
    ext g
    simp only [kernel, small, tableTheta, modKernelI, Finset.sum_apply, Pi.mul_apply,
      Pi.star_apply, starRingEnd_apply, Finset.mul_sum]
    rfl
  obtain ⟨A,_⟩ := r.1
  exact (Space.integral_comp_mul_right k A.2 A.1).1

variable {u : D.G}
lemma gram_total (T : Transport D j u) (z w : Tables j) :
    inner ℂ (T.V z) (T.V w) = inner ℂ z w := by
  conv_lhs => rw [PiLp.inner_apply, Fintype.sum_prod_type]
  conv_rhs => rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Eq.trans ?_ (Equiv.sum_comp T.p (fun i ↦ ∑ c : D.SmallClasses, inner ℂ (z (i,c)) (w (i,c))))
  exact Finset.sum_congr rfl fun i _ ↦ T.gram z w i

lemma covariance (T : Transport D j u) (x : H D j) (z : Tables j) :
    inner ℂ (T.U x) (explicitMap D j (T.V z)) = inner ℂ x (explicitMap D j z) := by
  choose _ κ hn e using cosetKernelSum_eq_fNatural (a := D.CarrierIndex ⊕ BigIndex j) j
  replace e ϑ i g := e ϑ (.fromCols 1 0) i g ((splittingV j ϑ).stackOverGenScalar i.1)
    (by erw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul]; simp)
  have hκ ϑ : κ ϑ ≠ 0 := fun h ↦
    D.finrank_rows_ne_zero ((D.finrank_rows_eq_finrank_goodForms j).trans
    (finrank_zero_iff_forall_zero.2 (eq_zero_of_integral_fNatural_tableTheta · (by simp [e ϑ, h]))))
  have U ϑ := inner_adjoint_comparisonForm j ϑ (e ϑ)
  apply mul_left_cancel₀ (show conj (κ 1) ≠ 0 by simp [hκ])
  unfold explicitMap
  rw [LinearMap.comp_apply, LinearMap.comp_apply, U 1, U 1]
  congr 1
  let I := fun (y : H D j) (w : Tables j) (i : MemberIndex j) ↦
    weight D j i * ∫ g, kernel D j y w i g ∂(D.spaceW j).quotMeasure
  change ∑ i, I (T.U x) (T.V z) i = ∑ i, I x z i
  refine Eq.trans ?_ (Equiv.sum_comp T.p (I x z))
  apply Finset.sum_congr rfl
  intro i _
  unfold I
  rw [← shift D j x z (T.p i) (translate D j u), ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  unfold kernel
  rw [T.right, T.bigEq i, T.smallEq, ← T.balance, map_mul, map_mul, map_mul]
  ring

lemma commute (T : Transport D j u) (x : H D j) :
    let A := explicitMap D j
    A (A.adjoint (T.U x)) = T.U (A (A.adjoint x)) := by
  let A := explicitMap D j
  have adj : A.adjoint (T.U x) = T.V (A.adjoint x) := by
    apply ext_inner_right ℂ
    intro w
    obtain ⟨z,rfl⟩ := T.V.surjective w
    rw [adjoint_inner_left, gram_total, adjoint_inner_left]
    exact covariance D j T x z
  change A (A.adjoint (T.U x)) = T.U (A (A.adjoint x))
  rw [adj]
  apply ext_inner_left ℂ
  intro w
  obtain ⟨y,rfl⟩ := T.U.surjective w
  refine (covariance D j T y (A.adjoint x)).trans ?_
  change inner ℂ y.val (A (A.adjoint x)).val =
    inner ℂ (T.U y).val (T.U (A (A.adjoint x))).val
  rw [T.action,T.action]
  exact (Space.inner_formRep ..).symm

lemma pairing (h : ∀ u, Nonempty (Transport D j u)) : PairingSymmetry D j := by
  let A := explicitMap D j
  let B := A ∘ₗ A.adjoint
  have lift (x : H D j) (e : MonoidAlgebra ℂ D.G) :
      ∃ y : H D j, y.val = sourceLabelOp D j e x.val ∧
        (B y).val = sourceLabelOp D j e (B x).val := by
    unfold sourceLabelOp
    induction e using MonoidAlgebra.induction_on with
    | of u =>
      obtain ⟨T⟩ := h u
      rw [asAlgebraHom_of]
      exact ⟨T.U x,T.action x, (congrArg Subtype.val (commute D j T x)).trans (T.action (B x))⟩
    | add e f he hf =>
      obtain ⟨y,hy,by'⟩ := he
      obtain ⟨z,hz,bz⟩ := hf
      exact ⟨y+z, by simp only [Submodule.coe_add,hy,hz,map_add,LinearMap.add_apply],
        by simp only [map_add,Submodule.coe_add,by',bz,LinearMap.add_apply]⟩
    | smul a e he =>
      obtain ⟨y,hy,by'⟩ := he
      exact ⟨a • y, by simp only [Submodule.coe_smul_of_tower,hy,map_smul,LinearMap.smul_apply],
        by simp only [map_smul,Submodule.coe_smul_of_tower,by',LinearMap.smul_apply]⟩
  intro s _ _ _ x y
  let e := labelIdemSum D s
  have he := labelIdemSum_central D s
  let Q := sourceLabelProj D j e he
  obtain ⟨w, hw, hb⟩ := lift y e
  have hq : w = Q y := Subtype.ext hw
  have eq : B (Q y) = Q (B y) := by rw [← hq]; exact Subtype.ext hb
  change inner ℂ (A.adjoint (Q x)) (A.adjoint y) = inner ℂ (A.adjoint x) (A.adjoint (Q y))
  rw [adjoint_inner_left, adjoint_inner_left]
  change inner ℂ (Q x) (B y) = inner ℂ x (B (Q y))
  rw [eq]
  exact sourceLabelProj_symmetric D j e he x (B y)

theorem heights (h : ∀ j u, Nonempty (Transport D j u)) :
    ∃ θ, D.IsFitFamily θ ∧ ∀ (j : D.LiftIndex) (s : Finset (LabelFamily D)),
      s ⊆ D.goodTupleFamilies →
      HeightLe ((Module.finrank ℂ (labelCut D j s) : ℝ) * (D.k * (D.logB * D.B₀ - D.dirCost)))
        (fun ι ↦ cutVolume j (labelCut D j s) 1 /
          cutVolume j (labelCut D j s) ((θ ι).powTwist j)) :=
  all_label_heights_of_pairing D (fun j ↦ pairing D j (h j))

/-- Local choices for class representatives. A phase may depend on both indices.
The compact rotation and class permutation are shared by all member rows. -/
structure Coordinates where
  p : Equiv.Perm (MemberIndex j)
  q : Equiv.Perm D.SmallClasses
  y : D.SmallClasses → GInf D.E (1 : D.SmallIndex → ℤˣ)
  phase : MemberIndex j → D.SmallClasses → ℂ
  unit : ∀ i c, conj (phase i c) * phase i c = 1

def rotation (y : GInf D.E (1 : D.SmallIndex → ℤˣ)) (v : SmallFormValues j) :
    SmallFormValues j := conjWeylRep (untwistedAuxPair j).colsMinus 0 y v

lemma rotation_inner (y : GInf D.E (1 : D.SmallIndex → ℤˣ)) (v w : SmallFormValues j) :
    inner ℂ (rotation D j y v) (rotation D j y w) = inner ℂ v w := by
  have g (a b : SmallFormValues j) : inner ℂ a b = gramForm (n := D.SmallIndex)
      (κ := (untwistedAuxPair j).colsMinus) a b := dotProduct_comm ..
  rw [g, g]
  exact gramForm_conjWeylRep (κ := (untwistedAuxPair j).colsMinus) (e := 0) y v w

def coordMap (C : Coordinates D j) (z : Tables j) : Tables j :=
  WithLp.toLp 2 fun ic ↦ C.phase ic.1 ic.2 •
    rotation D j (C.y ic.2) (z (C.p ic.1, C.q ic.2))

lemma coord_gram (C : Coordinates D j) (z w : Tables j) (i : MemberIndex j) :
    ∑ c : D.SmallClasses, inner ℂ (coordMap D j C z (i,c)) (coordMap D j C w (i,c)) =
    ∑ c : D.SmallClasses, inner ℂ (z (C.p i,c)) (w (C.p i,c)) := by
  refine Eq.trans ?_ (Equiv.sum_comp C.q (fun c ↦ inner ℂ (z (C.p i,c)) (w (C.p i,c))))
  apply Finset.sum_congr rfl
  intro c _
  change inner ℂ (C.phase i c • rotation D j (C.y c) (z (C.p i,C.q c)))
    (C.phase i c • rotation D j (C.y c) (w (C.p i,C.q c))) = _
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, C.unit, one_mul, rotation_inner]

def coordLinear (C : Coordinates D j) : Tables j →ₗ[ℂ] Tables j where
  toFun := coordMap D j C
  map_add' z w := by
    apply WithLp.ofLp_injective 2
    funext ic
    change C.phase ic.1 ic.2 • rotation D j (C.y ic.2)
      (z (C.p ic.1,C.q ic.2) + w (C.p ic.1,C.q ic.2)) = _
    unfold rotation
    rw [map_add, smul_add]
    rfl
  map_smul' a z := by
    apply WithLp.ofLp_injective 2
    funext ic
    change C.phase ic.1 ic.2 • rotation D j (C.y ic.2)
      (a • z (C.p ic.1,C.q ic.2)) = _
    unfold rotation
    rw [map_smul, smul_comm]
    rfl

lemma coord_bijective (C : Coordinates D j) : Function.Bijective (coordMap D j C) := by
  change Function.Bijective (coordLinear D j C)
  have pres (z w : Tables j) :
      inner ℂ (coordLinear D j C z) (coordLinear D j C w) = inner ℂ z w := by
    conv_lhs => rw [PiLp.inner_apply, Fintype.sum_prod_type]
    conv_rhs => rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Eq.trans ?_ (Equiv.sum_comp C.p (fun i ↦ ∑ c : D.SmallClasses, inner ℂ (z (i,c)) (w (i,c))))
    exact Finset.sum_congr rfl fun i _ ↦ coord_gram D j C z w i
  have inj : Function.Injective (coordLinear D j C) := by
    intro z w e
    apply ext_inner_left ℂ
    intro v
    rw [← pres v z, ← pres v w, e]
  exact ⟨inj, (coordLinear D j C).surjective_of_injective inj⟩

/-- Only the two kernel identities and the scalar balance remain for these coordinates. -/
theorem pairing_of_coordinates
    (h : ∀ u : D.G, ∃ (C : Coordinates D j) (a b : MemberIndex j → ℂ),
      (∀ i g, D.fNatural j i g = a i * D.fNatural j (C.p i) (g * translate D j u)) ∧
      (∀ z i g, small D j (coordMap D j C z) i g =
        b i * small D j z (C.p i) (g * translate D j u)) ∧
      ∀ i, weight D j i * conj (a i) * b i = weight D j (C.p i)) :
    PairingSymmetry D j := by
  apply pairing
  intro u
  obtain ⟨C,a,b,ha,hb,e⟩ := h u
  exact ⟨⟨Equiv.ofBijective _ (coord_bijective D j C), C.p, a, b, ha, hb, e,
    coord_gram D j C⟩⟩

section Glue
open Matrix Sum Classical
variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [Fintype n]
  [Fintype N] [Fintype m] [Fintype a] [WeilData E] {O : AuxPair E r n} {z}
  (V : DividedSplitting N m a O z) (s : Matrix a N O.chosenModulusSq.ResRing)
  (d : GL N O.chosenModulusSq.ResRing)

lemma stacked (X F : Matrix N r O.chosenModulusSq.ResRing) :
    V.stackOverGenScalar s * (F + d.val * (X - F)) = V.stackOverGenScalar s * F ↔
    V.stackOverGenScalar (s * d.val) * X = V.stackOverGenScalar (s * d.val) * F := by
  rw [Matrix.mul_add, add_eq_left]
  conv_rhs => rw [← sub_eq_zero, ← Matrix.mul_sub]
  simp only [DividedSplitting.stackOverGenScalar, fromRows_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_smul]
  have h (Z : Matrix a r O.chosenModulusSq.ResRing)
      (Y : Matrix N r O.chosenModulusSq.ResRing) :
      Z.fromRows (d.val * Y) = 0 ↔ Z.fromRows Y = 0 := by
    have hz (B : Matrix N r O.chosenModulusSq.ResRing) :
        Z.fromRows B = 0 ↔ Z = 0 ∧ B = 0 := by
      constructor
      · intro e
        exact ⟨Matrix.ext fun i j ↦ congrFun₂ e (Sum.inl i) j,
          Matrix.ext fun i j ↦ congrFun₂ e (Sum.inr i) j⟩
      · rintro ⟨rfl,rfl⟩
        ext (i|i) j <;> rfl
    rw [hz,hz]
    refine and_congr_right fun _ ↦ ⟨fun e ↦ ?_, fun e ↦ by rw [e, Matrix.mul_zero]⟩
    simpa [← Matrix.mul_assoc] using congrArg (fun B ↦ (d⁻¹).val * B) e
  exact h _ _

/-- Equality of the actual reduced-inverse tests, for arbitrary glued choices.
The triangular change acts before multiplication by Y and fixes its small block. -/
lemma glue_test {L L' : DividedLattice O} (h : V.IsGlued s L)
    (h' : V.IsGlued (s * d.val) L')
    (x x' : Matrix n r O.chosenModulusSq.ResRing)
    (hs : x'.submatrix (V.ε ∘ Sum.inr) _root_.id = x.submatrix (V.ε ∘ Sum.inr) _root_.id)
    (hb : x'.submatrix (V.ε ∘ Sum.inl) _root_.id =
      d.val * x.submatrix (V.ε ∘ Sum.inl) _root_.id +
        (inclMatrix O.chosenModulusSq.ResRing V.fixedEmb - d.val * inclMatrix O.chosenModulusSq.ResRing V.fixedEmb) *
          ((inclMatrix O.chosenModulusSq.ResRing z)ᵀ * x.submatrix (V.ε ∘ Sum.inr) _root_.id)) :
    L.reducedInverse * x' = V.genResidue • inclMatrix _ O.incl ↔
    L'.reducedInverse * x = V.genResidue • inclMatrix _ O.incl := by
  have e : (if L.reducedInverse * x' = V.genResidue • inclMatrix _ O.incl then (1 : ℂ) else 0) =
      (if L'.reducedInverse * x = V.genResidue • inclMatrix _ O.incl then (1 : ℂ) else 0) := by
    rw [h.indicator_eq_sum, h'.indicator_eq_sum]
    apply Finset.sum_congr rfl
    intro Y _
    refine if_congr ?_ rfl rfl
    have sub (A : Matrix n r O.chosenModulusSq.ResRing) {ι : Type} (f : ι → n) :
        (A * Y.val.val).submatrix f _root_.id = A.submatrix f _root_.id * Y.val.val := by
      ext i j
      rfl
    rw [sub,sub,sub,sub,hs]
    refine and_congr_right fun eq ↦ ?_
    rw [hb, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      eq, inclMatrix_transpose_mul_self, Matrix.mul_one]
    have ha (B F : Matrix N r O.chosenModulusSq.ResRing) :
        d.val * B + (F - d.val * F) = F + d.val * (B - F) := by
      rw [Matrix.mul_sub]
      abel
    rw [ha, stacked V s d]
  split_ifs at e <;> first | exact (one_ne_zero e).elim | exact (zero_ne_one e).elim | tauto

/-- The trace datum transforms contragrediently. -/
lemma trace_datum (X : Matrix N a O.chosenModulusSq.ResRing) :
    traceChar (𝔪 := O.chosenModulusSq) (s * d.val) ((d⁻¹).val * X) =
    traceChar (𝔪 := O.chosenModulusSq) s X := by
  unfold traceChar
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm (d⁻¹).val,
    Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Equality of the two delta tests for the small theta kernel. -/
lemma delta_datum (K : GL r O.chosenModulusSq.ResRing)
    (Q : GL m O.chosenModulusSq.ResRing)
    (J X : Matrix m r O.chosenModulusSq.ResRing) (h : Q.val * J = J * K.val) :
    X * K.val = J ↔ Q.val * X = J := by
  constructor
  · intro e
    have eq : Q.val * X * K.val = J * K.val := by rw [Matrix.mul_assoc, e, h]
    simpa [Matrix.mul_assoc] using congrArg (fun B ↦ B * (K⁻¹).val) eq
  · intro e
    have eq : Q.val * (X * K.val) = Q.val * J := by rw [← Matrix.mul_assoc, e, h]
    simpa [← Matrix.mul_assoc] using congrArg (fun B ↦ (Q⁻¹).val * B) eq
end Glue

end V019
#print axioms V019.pairing_of_coordinates
#print axioms V019.trace_datum
#print axioms V019.delta_datum
#print axioms V019.glue_test
#print axioms V019.shift
#print axioms V019.covariance
#print axioms V019.pairing
#print axioms V019.heights
