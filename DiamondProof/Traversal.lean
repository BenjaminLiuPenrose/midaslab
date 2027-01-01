module

public import DiamondProof.Bounds

@[expose] public section

/-! The executable count traverses sorted triples. We show that no
unordered triple is lost or repeated, including under the rank filter. -/

namespace Diamonds.Count

private theorem equal_rank {cells : List ℕ} {all : List Row} (hg : grading cells all = true)
    {x y z : Row} (hx : x ∈ all) (hy : y ∈ all) (hz : z ∈ all)
    (h : valid x y z = true) :
    rank cells x = rank cells y ∧ rank cells x = rank cells z := by
  simp only [grading, List.all_eq_true, beq_iff_eq] at hg
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  have hxy := hg x hx y hy
  have hxz := hg x hx z hz
  have hyz := hg y hy z hz
  rw [← h₁, ← h₃] at hxz
  rw [← h₂, ← h₄] at hyz
  omega

def choose (want b : Bool) : Bool := !want || b

def hit (want : Bool) (all : List Row) (x y z : Row) : Bool :=
  valid x y z && choose want (tight all x y z)

def one (want : Bool) (all : List Row) (x y : Row) : List Row → List (Finset ℕ)
  | [] => []
  | z :: zs => if hit want all x y z then {x.m,y.m,z.m} :: one want all x y zs
               else one want all x y zs

def two (want : Bool) (all : List Row) (x : Row) : List Row → List (Finset ℕ)
  | [] => []
  | y :: ys => one want all x y ys ++ two want all x ys

def three (want : Bool) (all : List Row) (cells : List ℕ) : List Row → List (Finset ℕ)
  | [] => []
  | x :: xs => two want all x (xs.filter (fun y => rank cells x == rank cells y)) ++
               three want all cells xs

variable {want : Bool} {all xs : List Row} {x y z : Row} {s : Finset ℕ} {cells : List ℕ}

theorem one_length :
    (one want all x y xs).length = ((inner all x y xs).filter (choose want)).length := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    cases hv : valid x y z <;> cases hc : choose want (tight all x y z) <;>
      simp [one, inner, hit, hv, hc, ih]

theorem two_length :
    (two want all x xs).length = ((middle all x xs).filter (choose want)).length := by
  induction xs with
  | nil => rfl
  | cons z zs ih => simp [two, middle, one_length, ih]

theorem three_length :
    (three want all cells xs).length = ((outer all cells xs).filter (choose want)).length := by
  induction xs with
  | nil => rfl
  | cons z zs ih => simp [three, outer, two_length, ih]

theorem mem_one :
    s ∈ one want all x y xs ↔
      ∃ z ∈ xs, s = {x.m,y.m,z.m} ∧ hit want all x y z = true := by
  induction xs with
  | nil => simp [one]
  | cons z zs ih =>
    cases h : hit want all x y z <;> simp [one, h, ih]

def Inc (xs : List Row) := xs.Pairwise (fun a b => a.m < b.m)

theorem mem_two (h : Inc xs) :
    s ∈ two want all x xs ↔
      ∃ y ∈ xs, ∃ z ∈ xs, y.m < z.m ∧ s = {x.m,y.m,z.m} ∧ hit want all x y z = true := by
  induction xs with
  | nil => simp [two]
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.pairwise_cons.mp h
    rw [two, List.mem_append, mem_one, ih ht]
    constructor
    · rintro (⟨z,hz,hs,hv⟩|⟨u,hu,z,hz,hn,hs,hv⟩)
      · exact ⟨y, .head _, z, .tail _ hz, hy _ hz, hs, hv⟩
      · exact ⟨u, .tail _ hu, z, .tail _ hz, hn, hs, hv⟩
    · rintro ⟨u,hu,z,hz,hn,hs,hv⟩
      rcases List.mem_cons.mp hz with rfl|hz'
      · rcases List.mem_cons.mp hu with rfl|hu
        · exact (lt_irrefl _ hn).elim
        · exact (lt_asymm hn (hy _ hu)).elim
      rcases List.mem_cons.mp hu with rfl|hu
      · exact Or.inl ⟨z,hz',hs,hv⟩
      · exact Or.inr ⟨u,hu,z,hz',hn,hs,hv⟩

theorem mem_three (hg : grading cells all = true) (h : Inc xs) (hsub : xs ⊆ all) :
    s ∈ three want all cells xs ↔
      ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs,
        a.m < b.m ∧ b.m < c.m ∧ s = {a.m,b.m,c.m} ∧ hit want all a b c = true := by
  induction xs with
  | nil => simp [three]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
    have hsub' : xs ⊆ all := fun _ h' => hsub (.tail x h')
    rw [three, List.mem_append, mem_two (List.Pairwise.filter _ ht), ih ht hsub']
    constructor
    · rintro (⟨b,hb,c,hc,hn,hs,hv⟩ | ⟨a,ha,b,hb,c,hc,h1,h2,hs,hv⟩)
      · have hb' := (List.mem_filter.mp hb).1
        have hc' := (List.mem_filter.mp hc).1
        exact ⟨x, .head _, b, .tail _ hb', c, .tail _ hc', hx _ hb', hn, hs, hv⟩
      · exact ⟨a, .tail _ ha, b, .tail _ hb, c, .tail _ hc, h1,h2,hs,hv⟩
    · rintro ⟨a,ha,b,hb,c,hc,h1,h2,hs,hv⟩
      have hb' : b ∈ xs := by
        rcases List.mem_cons.mp hb with rfl|hb
        · rcases List.mem_cons.mp ha with rfl|ha
          · exact (lt_irrefl _ h1).elim
          · exact (lt_asymm h1 (hx _ ha)).elim
        exact hb
      have hc' : c ∈ xs := by
        rcases List.mem_cons.mp hc with rfl|hc
        · exact (lt_asymm h2 (hx _ hb')).elim
        exact hc
      rcases List.mem_cons.mp ha with rfl|ha
      · have ⟨hb'',hc''⟩ := equal_rank hg (hsub (.head _)) (hsub hb) (hsub hc)
          (Bool.and_eq_true _ _ |>.mp hv).1
        exact Or.inl ⟨b, List.mem_filter.mpr ⟨hb',beq_iff_eq.mpr hb''⟩,
          c, List.mem_filter.mpr ⟨hc',beq_iff_eq.mpr hc''⟩,h2,hs,hv⟩
      · exact Or.inr ⟨a,ha,b,hb',c,hc',h1,h2,hs,hv⟩

theorem nodup_one (h : Inc xs) (xy : x.m < y.m)
    (hy : ∀ z ∈ xs, y.m < z.m) : (one want all x y xs).Nodup := by
  induction xs with
  | nil => simp [one]
  | cons z zs ih =>
    obtain ⟨hz, ht⟩ := List.pairwise_cons.mp h
    have h1 := hy z (.head _)
    have ih' := ih ht (fun w hw => hy w (.tail _ hw))
    rw [one]
    split
    · refine List.nodup_cons.mpr ⟨?_,ih'⟩
      intro hs
      obtain ⟨w, hw,he,_⟩ := mem_one.mp hs
      have hm : z.m ∈ ({x.m,y.m,w.m} : Finset ℕ) := by rw [← he]; simp
      have := hz w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · exact ih'

theorem nodup_two (h : Inc xs) (hx : ∀ z ∈ xs, x.m < z.m) :
    (two want all x xs).Nodup := by
  induction xs with
  | nil => simp [two]
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.pairwise_cons.mp h
    have h1 := hx y (.head _)
    rw [two, List.nodup_append]
    refine ⟨nodup_one ht h1 hy, ih ht (fun z hz => hx z (.tail _ hz)), ?_⟩
    intro a ha b hb he
    obtain ⟨z, _, rfl,_⟩ := mem_one.mp ha
    obtain ⟨u, hu, w, hw, _, rfl,_⟩ := (mem_two ht).mp hb
    have hm : y.m ∈ ({x.m,u.m,w.m} : Finset ℕ) := by rw [← he]; simp
    have := hy u hu
    have := hy w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega

theorem nodup_three (hg : grading cells all = true) (h : Inc xs) (hsub : xs ⊆ all) :
    (three want all cells xs).Nodup := by
  induction xs with
  | nil => simp [three]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
    have hs : xs ⊆ all := fun _ h' => hsub (.tail x h')
    have hf := List.Pairwise.filter (fun y => rank cells x == rank cells y) ht
    rw [three, List.nodup_append]
    refine ⟨nodup_two hf (fun z hz => hx z (List.mem_filter.mp hz).1), ih ht hs, ?_⟩
    intro a ha b hb he
    obtain ⟨_,_,_,_,_,rfl,_⟩ := (mem_two hf).mp ha
    obtain ⟨u,hu,v,hv,w,hw,_,_,rfl,_⟩ := (mem_three hg ht hs).mp hb
    have hm : x.m ∈ ({u.m,v.m,w.m} : Finset ℕ) := by rw [← he]; simp
    have := hx u hu
    have := hx v hv
    have := hx w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega

end Diamonds.Count
