import Rule30.DoubleTapeProbeBand

/-! Raw inter-layer coupling without a decoder. On the same marked
trajectory, find two visits with equal values on the deeper tap.
The shallower tap differs, all higher rays below the marker agree,
and the next macro-step writes *different* deeper bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
set_option Elab.async false

/-- The gap between the two taps can include helper cells. -/
structure Coupled (x y : Row) (k : Nat) : Prop where
  front : Rightmost (clearEast y) (clearEast x) (tap k)
  equal : x (tap (k+1))=y (tap (k+1))
  split : frame x 64640 (tap (k+1))≠frame y 64640 (tap (k+1))

variable {x y : Row} {a b n m k : Nat}

private theorem changes (f : Nat → Bool) (u : Nat) (h : f 0≠f u) :
    ∃ i<u, f i≠f (i+1) := by
  induction u with
  | zero => contradiction
  | succ u ih =>
    by_cases e : f u=f (u+1)
    · obtain ⟨i,l,g⟩ := ih (fun q => h (q.trans e))
      exact ⟨i,by omega,g⟩
    exact ⟨u,by omega,e⟩

private theorem xor_choice (u v w z : Bool) (h : (u ^^ v)≠(w ^^ z)) :
    (u=v ∧ w≠z) ∨ (u=(!v) ∧ w≠(!z)) := by decide +revert

private theorem triple (a k : Nat) :
    Rightmost (age (a+3*radix k)) (age a) (tap k) := by
  have p := toggle (a+radix k) k
  have r := toggle (a+radix k+radix k) k
  rw [show a+3*radix k=a+radix k+radix k+radix k by omega]
  refine ⟨?_,fun j hi => (r.2 j hi).trans ((p.2 j hi).trans ((toggle a k).2 j hi))⟩
  rw [splash,splash,Bool.not_not]
  exact (toggle a k).1

private theorem contact (a k : Nat) :
    ∃ i<radix k, ∃ j,
      (j=i+radix k ∨ j=i+3*radix k) ∧
      Rightmost (age (a+j)) (age (a+i)) (tap k) ∧
      age (a+i) (tap (k+1))=age (a+j) (tap (k+1)) ∧
      age (a+i+1) (tap (k+1))≠age (a+j+1) (tap (k+1)) := by
  let f := fun i => age (a+i) (tap (k+1))
  have g (i : Nat) : f (i+radix k+radix k)= !f i := by
    unfold f
    rw [show a+(i+radix k+radix k)=a+i+radix (k+1) by rw [radix.double];omega,splash]
  let d := fun i => f i ^^ f (i+radix k)
  have ne : d 0≠d (radix k) := by
    have v := g 0
    rw [Nat.zero_add] at v
    unfold d
    rw [Nat.zero_add,v]
    cases f 0 <;> cases f (radix k) <;> decide
  obtain ⟨i,lt,e⟩ := changes d _ ne
  rcases xor_choice _ _ _ _ e with q|q
  · refine ⟨i,lt,i+radix k,Or.inl rfl,?_,q.1,?_⟩
    · rw [←Nat.add_assoc]
      exact toggle _ _
    rw [show a+i+1=a+(i+1) by omega,show a+(i+radix k)+1=a+(i+1+radix k) by omega]
    exact q.2
  refine ⟨i,lt,i+3*radix k,Or.inr rfl,?_,?_,?_⟩
  · rw [←Nat.add_assoc]
    exact triple _ _
  · change f i=f (i+3*radix k)
    rw [show i+3*radix k=i+radix k+radix k+radix k by omega,g]
    exact q.1
  rw [show a+i+1=a+(i+1) by omega,
    show a+(i+3*radix k)+1=a+(i+1+radix k+radix k+radix k) by omega]
  change f (i+1)≠f (i+1+radix k+radix k+radix k)
  rw [g]
  exact q.2

private theorem couple (h : Live x a (n+1)) (v : Live y b (m+1))
    (t : Rightmost (age b) (age a) (tap k))
    (e : age a (tap (k+1))=age b (tap (k+1)))
    (q : age (a+1) (tap (k+1))≠age (b+1) (tap (k+1))) :
    Coupled x y k := by
  have lt : tap (k+1)<11 := by have := (tap.bounds (k+1)).2;omega
  exact ⟨by rw [v.past,h.past];exact t,
    by rw [v.west _ lt,h.west _ lt];exact e,
    by rw [v.step.west _ lt,h.step.west _ lt];exact q⟩

/-- For every pair of successive layers on one unedited trajectory,
a change gets through in one opening interval. -/
theorem Live.coupled (h : Live x a n) (le : 4*radix k≤n) :
    ∃ i<radix k, ∃ j, (j=i+radix k ∨ j=i+3*radix k) ∧ j<n ∧
      Coupled (frame x (duration i)) (frame x (duration j)) k := by
  obtain ⟨i,lt,j,w,t,e,q⟩ := Counter.contact a k
  have p := radix.min k
  have r := h.advance (i:=i) (by omega)
  have s := h.advance (i:=j) (by omega)
  rw [show n-i=n-(i+1)+1 by omega] at r
  rw [show n-j=n-(j+1)+1 by omega] at s
  exact ⟨i,lt,j,w,by omega,couple r s t e q⟩

/-- The experiment also works with the *same* positive eastern
input, even if just one more opening remains. -/
theorem load.coupled (a k n : Nat) :
    ∃ i<radix k, ∃ j, (j=i+radix k ∨ j=i+3*radix k) ∧
      let u := load (a+i) (n+1)
      let v := load (a+j) (n+1)
      Rightmost v u (tap k) ∧ Coupled u v k := by
  obtain ⟨i,lt,j,w,t,e,q⟩ := contact a k
  refine ⟨i,lt,j,w,?_,couple (load.live ..) (load.live ..) t e q⟩
  have lo : tap k<11 := by have := (tap.bounds k).2;omega
  refine ⟨by rw [load,load,if_pos lo,if_pos lo];exact t.1,?_⟩
  intro r hi
  rw [load,load]
  split
  · exact t.2 r hi
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
