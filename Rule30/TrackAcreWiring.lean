import Rule30.TrackAcreTransfer

/-! A length-m installation by constants and copies of one input
bit per cell. The two templates for a given length are independent
of the mixed input. Time zero is one tick before the first X data. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open TrackRibbon (Group useful)
set_option Elab.async false
set_option maxRecDepth 2500

def datum (a : Bool) : Group := (false,false,a,false)
def basis (w : Word) := w.map datum
def active (w : Word) := run (install (basis w) false) 275
def lead (m i : Nat) := site (count m) i+1
def Band (m i : Nat) (z : Int) : Prop :=
  -275<z ∧ z≤lead m i ∧ (i+1<m → lead m (i+1)<z)

instance (m i : Nat) (z : Int) : Decidable (Band m i z) := by unfold Band;infer_instance

theorem apart {m i j : Nat} {z : Int} (e : i<j) (k : j<m)
    (a : Band m i z) (b : Band m j z) : False := by
  have h := a.2.2 (by omega)
  have f := b.2.1
  have p : index (i+1)≤index j := by
    rcases Nat.eq_or_lt_of_le (show i+1≤j by omega) with r|r
    · rw [r];exact Nat.le_refl _
    exact Nat.le_of_lt (monotone r)
  unfold lead site at *
  omega

theorem disjoint {m i j : Nat} {z : Int} (h : i<m) (k : j<m)
    (a : Band m i z) (b : Band m j z) : i=j := by
  by_cases e : i<j
  · exact False.elim (apart e k a b)
  by_cases f : j<i
  · exact False.elim (apart f h b a)
  omega

theorem active_at (u v : Word) (a : Bool) :
    active (u++a::v)=run (row (basis u) (basis v) (datum false) false a) 275 := by
  simp [active,basis,row,groups,set,datum]

theorem positive (u v : Word) (a : Bool) :
    active (u++a::v) (lead (u.length+1+v.length) u.length)=a := by
  rw [active_at]
  have e := arrives (basis u) (basis v) (set (datum false) a) false
  simp only [Prod.mk.injEq] at e
  have h := e.1
  simp only [List.length_append,List.length_cons,basis,List.length_map,
    show u.length+(v.length+1)=u.length+1+v.length by omega] at h
  exact h

theorem outside (u v : Word) (z : Int) (e : ¬Band (u.length+1+v.length) u.length z) :
    active (u++false::v) z=active (u++true::v) z := by
  rw [active_at,active_at]
  by_cases l : z≤ -275
  · exact same_west _ _ _ _ _ _ l
  by_cases r : lead (u.length+1+v.length) u.length<z
  · apply (front _ _ _ _ _).2
    unfold lead at r
    simp only [total,basis,List.length_map]
    omega
  have h : u.length+1<u.length+1+v.length ∧ z≤lead (u.length+1+v.length) (u.length+1) := by
    unfold Band at e;omega
  cases v with
  | nil => simp at h
  | cons a v =>
    apply before_west
    simp only [total,basis,List.length_cons,List.length_map]
    exact h.2

theorem sweep (u w v : Word) (z : Int) (l : w.length=v.length)
    (h : ∀i,i<w.length → Band (u.length+w.length) (u.length+i) z → w[i]?=v[i]?) :
    active (u++w) z=active (u++v) z := by
  induction w generalizing u v with
  | nil => cases v <;> simp_all
  | cons a w ih =>
    cases v with
    | nil => simp at l
    | cons b v =>
    have first : active (u++a::w) z=active (u++b::w) z := by
      by_cases f : Band (u.length+1+w.length) u.length z
      · have t := h 0 (by simp) (by
          rw [List.length_cons,Nat.add_zero,show u.length+(w.length+1)=u.length+1+w.length by omega]
          exact f)
        have : a=b := Option.some.inj t
        rw [this]
      have d := outside u w z f
      cases a <;> cases b
      · rfl
      · exact d
      · exact d.symm
      · rfl
    rw [first]
    have g := ih (u++[b]) v (by simpa using l) (by
      intro i m q
      have d := h (i+1) (by simp [m])
      rw [List.length_cons,show u.length+(w.length+1)=u.length+1+w.length by omega,
        show u.length+(i+1)=u.length+1+i by omega] at d
      simp only [List.length_append,List.length_singleton] at q
      exact d q)
    simpa using g

theorem local_cell (w v : Word) (z : Int) (l : w.length=v.length)
    (h : ∀i,i<w.length → Band w.length i z → w[i]?=v[i]?) : active w z=active v z :=
  sweep [] w v z l (by simpa using h)

def choose (w : Word) (z : Int) : Bool :=
  (List.range w.length).any (fun i => decide (Band w.length i z) && w[i]?.getD false)

theorem selected (w : Word) (z : Int) (i : Nat) (h : i<w.length) (e : Band w.length i z) :
    choose w z=w[i] := by
  apply Bool.eq_iff_iff.mpr
  rw [choose,List.any_eq_true]
  constructor
  · rintro ⟨j,l,r⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq] at r
    have k : j<w.length := List.mem_range.mp l
    have a := disjoint h k e r.1
    subst j
    simpa [h] using r.2
  intro p
  exact ⟨i,List.mem_range.mpr h,by simp [h,e,p]⟩

def template (m : Nat) (a : Bool) := active (List.replicate m a)
def copy (w : Word) : Row := fun z => template w.length (choose w z) z

theorem wired (w : Word) : copy w=active w := by
  funext z
  symm
  apply local_cell w (List.replicate w.length (choose w z)) z (by simp)
  intro i h e
  rw [selected _ _ _ h e]
  simp [h,List.getElem?_replicate]

end Rule30.TrackAcre
