import Rule30.DoubleRelayBobbinTrackLatchPattern

/-! Local geometry of the high letters in a literal generation.
A segment records the possible first and last high and the admissible
distances between successive highs inside it. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def front (w : Word) (i : Nat) :=
  w[i]?=some true ∧ ∀k,w[k]?=some true → i≤k

def back (w : Word) (i : Nat) :=
  w[i]?=some true ∧ ∀k,w[k]?=some true → k≤i

def edge (w : Word) (i j : Nat) :=
  w[i]?=some true ∧ w[j]?=some true ∧ i<j ∧ ∀k,i<k → k<j → w[k]?≠some true

def inside (i d : Nat) :=
  7≤d ∧ d≤13 ∧ (i%4≤1 → 8≤d+i%2 ∧ d+i%2≤11)

structure Segment (w : Word) (a b : Nat → Prop) : Prop where
  aligned : w.length%4=0
  first : ∃i,front w i ∧ a i
  last : ∃i,back w i ∧ b (w.length-i)
  inner : ∀i j,edge w i j → inside i (j-i)

variable {w v : Word} {i j : Nat} {a b c d : Nat → Prop}

theorem bound (h : w[i]?=some true) : i<w.length := (List.getElem?_eq_some_iff.mp h).choose

theorem front_left (h : front w i) (v : Word) : front (w++v) i := by
  refine ⟨by rw [List.getElem?_append_left (bound h.1),h.1],?_⟩
  intro k t
  by_cases z : k<w.length
  · rw [List.getElem?_append_left z] at t
    exact h.2 _ t
  have := bound h.1
  omega

theorem back_right (h : back v j) (w : Word) : back (w++v) (w.length+j) := by
  refine ⟨by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,h.1],?_⟩
  intro k t
  by_cases z : k<w.length
  · omega
  rw [List.getElem?_append_right (by omega)] at t
  have := h.2 _ t
  omega

theorem Segment.join (x : Segment w a b) (y : Segment v c d)
    (h : ∀i j,i<w.length → b (w.length-i) → c j → inside i (w.length-i+j)) :
    Segment (w++v) a d := by
  obtain ⟨u,r,s⟩ := x.first
  obtain ⟨t,p,q⟩ := y.last
  refine ⟨by rw [List.length_append];have := x.aligned;have := y.aligned;omega,
    ⟨u,front_left r v,s⟩,⟨w.length+t,back_right p w,?_⟩,?_⟩
  · rw [List.length_append,Nat.add_sub_add_left]
    exact q
  rintro i j ⟨e,f,l,g⟩
  by_cases d : j<w.length
  · rw [List.getElem?_append_left d] at f
    rw [List.getElem?_append_left (by omega)] at e
    apply x.inner i j
    refine ⟨e,f,l,?_⟩
    intro k j1 j2 m
    exact g k j1 j2 (by rw [List.getElem?_append_left (by omega),m])
  rw [List.getElem?_append_right (by omega)] at f
  by_cases m : i<w.length
  · rw [List.getElem?_append_left m] at e
    obtain ⟨z,u,bz⟩ := x.last
    obtain ⟨k,r,ck⟩ := y.first
    have z1 := u.2 _ e
    have k1 := r.2 _ f
    have z2 : i=z := by
      have t := bound u.1
      apply Nat.le_antisymm z1
      apply Nat.le_of_not_gt
      intro o
      exact g z o (by omega) (by rw [List.getElem?_append_left t,u.1])
    have k2 : j=w.length+k := by
      by_cases o : w.length+k<j
      · exact False.elim (g (w.length+k) (by omega) o
          (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,r.1]))
      omega
    subst z
    rw [show j-i=w.length-i+k by omega]
    exact h _ _ m bz ck
  rw [List.getElem?_append_right (by omega)] at e
  have b := y.inner (i-w.length) (j-w.length) ⟨e,f,by omega,by
    intro k j1 j2 z
    exact g (w.length+k) (by omega) (by omega)
      (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,z])⟩
  have := x.aligned
  unfold inside at *
  omega

theorem single {n : Nat} (p : w.length%4=0) (e : w[n]?=some true)
    (z : ∀i : Fin w.length,w[i.val]?=some true → i.val=n)
    (u : a n) (v : b (w.length-n)) : Segment w a b := by
  have y (i : Nat) (x : w[i]?=some true) : i=n := z ⟨i,bound x⟩ x
  refine ⟨p,⟨n,⟨e,fun i h => by rw [y i h];omega⟩,u⟩,
    ⟨n,⟨e,fun i h => by rw [y i h];omega⟩,v⟩,?_⟩
  rintro i j ⟨s,t,r,_⟩
  rw [y i s,y j t] at r
  omega

theorem Segment.left (x : Segment w a b) (s : ∀i,a i → c i) : Segment w c b := by
  obtain ⟨i,q,r⟩ := x.first
  exact ⟨x.aligned,⟨i,q,s i r⟩,x.last,x.inner⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
