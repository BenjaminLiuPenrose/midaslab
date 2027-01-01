module

public import CsdProof.Group
public import CsdProof.Param

@[expose] public section

namespace Csd.Family

variable {p n : ℕ}

private theorem even_pow {v : W p n} (he : ¬odd v.a) (k : ℕ) :
    v^k = (⟨k*v.x, v.a^k⟩ : W p n) := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [pow_succ',ih]
    apply W.ext
    · simp [mul_x,he,add_mul,add_comm]
    · simp [pow_succ']

private theorem small [Fact p.Prime] {H : Subgroup (W p n)} {t : ZMod p}
    (h : (⟨t,1⟩ : W p n) ∈ H) (hu : u ∉ H) : t = 0 := by
  by_contra hn
  have k := H.pow_mem h (t⁻¹).val
  rw [even_pow (v := ⟨t,1⟩) not_odd_one, ZMod.natCast_zmod_val] at k
  exact hu (by simpa [u,hn] using k)

theorem eq_full_of_mem [Fact p.Prime] {H : Subgroup (W p n)}
    (hu : u ∈ H) : full (H.map proj) = H := by
  have all (t : ZMod p) : (⟨t,1⟩ : W p n) ∈ H := by
    have k := H.pow_mem hu t.val
    rw [even_pow (v := u) not_odd_one, ZMod.natCast_zmod_val] at k
    simpa [u] using k
  ext v
  constructor
  · rintro ⟨w,hw,e⟩
    change w.a = v.a at e
    have k : (⟨v.x-w.x,1⟩ : W p n) * w = v := by
      apply W.ext
      · simp [mul_x]
      · simp [e]
    rw [← k]
    exact H.mul_mem (all _) hw
  · exact fun hv => ⟨v,hv,rfl⟩

private theorem even_zero [Fact p.Prime] (hp : 2 < p) {H : Subgroup (W p n)}
    (hu : u ∉ H) {v : W p n} (hv : v ∈ H) (he : ¬odd v.a) : v.x = 0 := by
  have h := H.pow_mem hv (Nat.card (V n))
  rw [even_pow he, pow_card_eq_one'] at h
  have hz := small h hu
  have hn : (Nat.card (V n) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp (coprime_V hp n)
  exact (mul_eq_zero.mp hz).resolve_left hn

private theorem eq_graph_of_not_mem [Fact p.Prime] (hp : 2 < p) {H : Subgroup (W p n)} (hu : u ∉ H) (i : ZMod p)
    (hi : ∀ v ∈ H, odd v.a → v.x = i) :
    graph i (H.map proj) = H := by
  have hf (v : W p n) (hv : v ∈ H) : lift i v.a = v := by
    refine W.ext ?_ rfl
    rw [lift_x]
    split
    · exact (hi v hv ‹_›).symm
    · exact (even_zero hp hu hv ‹_›).symm
  ext v
  constructor
  · rintro ⟨a,⟨w, hw,rfl⟩,rfl⟩
    change lift i w.a ∈ H
    rwa [hf w hw]
  · exact fun hv => ⟨v.a,⟨v,hv,rfl⟩,hf v hv⟩

def decode : Param p n → Subgroup (W p n)
  | .inl B => full B
  | .inr (.inl B) => graph 0 B.val
  | .inr (.inr (i,B)) => graph i B.val

theorem decode_surjective [Fact p.Prime] (hp : 2 < p) : Function.Surjective (decode (p := p) (n := n)) := by
  intro H
  by_cases hu : u ∈ H
  · exact ⟨.inl (H.map proj),eq_full_of_mem hu⟩
  by_cases ha : active (H.map proj)
  · obtain ⟨a,⟨v,hv,rfl⟩,he⟩ := ha
    change odd v.a at he
    refine ⟨.inr (.inr (v.x,⟨H.map proj,⟨v.a,⟨v,hv,rfl⟩,he⟩⟩)), eq_graph_of_not_mem hp hu v.x ?_⟩
    intro w hw h
    have hn : ¬odd (w*v).a := by simp [odd_mul,h,he]
    have z := even_zero hp hu (H.mul_mem hw hv) hn
    simp only [mul_x, h, ↓reduceIte, ← sub_eq_add_neg] at z
    exact sub_eq_zero.mp z
  · refine ⟨.inr (.inl ⟨H.map proj,ha⟩),eq_graph_of_not_mem hp hu 0 ?_⟩
    exact fun w hw h => (ha ⟨w.a,⟨w,hw,rfl⟩,h⟩).elim

theorem full_inj : Function.Injective (full (p := p) (n := n)) := by
  intro B C h
  ext a
  have he : (⟨0,a⟩ : W p n) ∈ full B ↔ (⟨0,a⟩ : W p n) ∈ full C := by rw [h]
  exact he

theorem graph_base {B C : Subgroup (V n)} {i j : ZMod p} (h : graph i B = graph j C) :
    B = C := by
  have recov (k : ZMod p) (S : Subgroup (V n)) : (graph k S).map proj = S := by
    ext a
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (mem_graph.mp hw).1
    · exact fun ha => ⟨lift k a,⟨a,ha,rfl⟩,rfl⟩
  exact (recov i B).symm.trans ((congrArg (fun H : Subgroup (W p n) => H.map proj) h).trans (recov j C))

private theorem separate [Fact p.Prime] (B C : Subgroup (V n)) (i : ZMod p) : full B ≠ graph i C := by
  intro h
  have h' : u ∈ full (p:=p) B := B.one_mem
  rw [h,mem_graph] at h'
  simpa [u] using h'.2

private theorem active_inj {B C : Subgroup (V n)} {i j : ZMod p}
    (h : graph i B = graph j C) (hb : active B) : i = j := by
  obtain ⟨a,ha,ho⟩ := hb
  have k : lift i a ∈ graph i B := ⟨a,ha,rfl⟩
  rw [h,mem_graph] at k
  simpa [lift_x,ho] using k.2

theorem decode_injective [Fact p.Prime] : Function.Injective (decode (p := p) (n := n)) := by
  rintro (B | B | ⟨i,B⟩) (C | C | ⟨j,C⟩) h
  · rw [full_inj h]
  · exact (separate _ _ _ h).elim
  · exact (separate _ _ _ h).elim
  · exact (separate _ _ _ h.symm).elim
  · rw [show B = C from Subtype.ext (graph_base h)]
  · exact (B.property ((graph_base h).symm ▸ C.property)).elim
  · exact (separate _ _ _ h.symm).elim
  · exact (C.property (graph_base h ▸ B.property)).elim
  · rw [show B = C from Subtype.ext (graph_base h),active_inj h B.property]

noncomputable def classify [Fact p.Prime] (hp : 2 < p) : Param p n ≃ Subgroup (W p n) :=
  Equiv.ofBijective decode ⟨decode_injective,decode_surjective hp⟩

end Csd.Family
