import Rule30.LampStopMeterLiveTest

/-!
Conjoin arbitrarily many predicates of running parity, retaining
the complete count of failed checks up to the terminal receiver.
The decision uses the same eight-bit vertical word in every case.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 16000000

namespace Field.Machine.Finite.Beacon.Parity
open Dispatch (Selected)

def check (p q a b : Bits) (n : Nat) :=
  Dispatch.monitor (script a b) p q (35+39*n)

def clear (a b : Bits) (n : Nat) :=
  ∀k≤n,b k=true → bit a k (n-k+1)=false

theorem final (a b : Bits) (m : Nat) :
    Dispatch.answerAt (script a b) m 4 true=⟨result a m,count a b m⟩ := by
  let p : Bits := fun j => decide (j=m)
  have h : Selected p p m := by
    refine ⟨by simp [p],by simp [p],?_⟩
    intro j l
    simp [p,show j≠m by omega]
  have r := Dispatch.report (script a b) h
  obtain ⟨s,g⟩ := (unique (first a b h) _ _).mp r
  let z := Dispatch.answerAt (script a b) m 4 true
  have q : z.pulses=count a b m := by
    rw [g] at s
    unfold due at s
    unfold z
    omega
  change z=_
  change z.data=_ at g
  cases u : z
  rw [u] at q g
  simp only at q g
  rw [q,g]

theorem all (a b : Bits) (k d : Nat) :
    total a b k d=0 ↔ ∀j,k≤j → j<k+d → b j=true → bit a j (k+d-j)=false := by
  induction d generalizing k with
  | zero => exact iff_of_true rfl (by intros;omega)
  | succ d ih =>
    rw [total,Nat.add_eq_zero_iff,ih]
    constructor
    · rintro ⟨t,g⟩ j p q z
      by_cases e : j=k
      · subst j
        rw [show k+(d+1)-k=d+1 by omega]
        simpa [z] using g
      rw [show k+(d+1)-j=k+1+d-j by omega]
      exact t j (by omega) (by omega) z
    intro t
    refine ⟨?_,?_⟩
    · intro j h l
      rw [show k+1+d-j=k+(d+1)-j by omega]
      exact t _ (by omega) (by omega)
    by_cases z : b k=true
    · have g := t k (by omega) (by omega) z
      rw [show k+(d+1)-k=d+1 by omega] at g
      simp [g]
    simp [z]

theorem predicate (a b : Bits) (n : Nat) : total a b 0 (n+1)=0 ↔ clear a b n := by
  rw [all,clear]
  constructor
  · intro g j l
    rw [show n-j+1=0+(n+1)-j by omega]
    exact g j (by omega) (by omega)
  intro g j _ l
  rw [show 0+(n+1)-j=n-j+1 by omega]
  exact g _ (by omega)

theorem detect (p q a b : Bits) (n : Nat) (l : ∀j<n,(p j && q j)=false) :
    Cap.rings (check p q a b n) ↔ p n=true ∧ q n=true ∧ clear a b n := by
  have bound (m : Nat) (h : Selected p q m) : n≤m := by
    by_cases e : m<n
    · have t := l _ e
      rw [h.1,h.2.1] at t
      contradiction
    omega
  rw [check,Dispatch.test _ _ _ _ (by
    intro m h
    rw [final,count]
    have r := bound m h
    dsimp only
    omega)]
  constructor
  · rintro ⟨m,h,g⟩
    have t := bound _ h
    rw [final,count] at g
    dsimp only at g
    have e : m=n := by omega
    subst m
    exact ⟨h.1,h.2.1,(predicate _ _ _).mp (by omega)⟩
  rintro ⟨p,q,h⟩
  refine ⟨n,⟨p,q,l⟩,?_⟩
  rw [final,count,(predicate _ _ _).mpr h]
  rfl

end Field.Machine.Finite.Beacon.Parity
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
