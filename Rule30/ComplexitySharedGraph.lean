import Rule30.ComplexitySharedAddress
import Rule30.ComplexityRouteFunctional
import Rule30.ComplexityAlarm

/-! Two physical encodings of the same route. One uses a single timed
bit. The other uses a fixed stationary detector over the entire future.
The optional totality promise is needed only away from the target. -/
namespace Rule30.Complexity.Uniform.Route.Shared
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
open Rotor.Cap (detector)
set_option maxHeartbeats 5000000
set_option Elab.async false
variable {α : Type} {n : Nat}

theorem detects (v : α → Bool) (a : Edges α n) (full : Bool) (f : Next n)
    (h : Graph v a f) (b : Valid full f) (d t : Nat) (x z : Fin n) :
    detector.eventually (Alarm.row (program a full d t x (some z) 0) v) ↔ go f d t x=some z := by
  rw [Alarm.occurs,result a full v f h b]
  suffices u : ∀b : Bool,flip 0 b 2≠2 ↔ b=true by rw [u,test,decide_eq_true_eq]
  decide +kernel

variable (g : Arc n → Bool) (full : Bool) (z : Fin n)
def Promise := full=true → ∀x,x≠z → ∃y,g (x,y)=true

theorem valid (f : Fin n → Option (Fin n)) (p : Promise g full z)
    (h : ∀x y,g (x,y)=decide (f x=some y)) : Valid full (fun _=>stop f z) := by
  intro e _ x
  change (stop f z x).isSome=true
  by_cases q : x=z
  · rw [stop,if_pos q];rfl
  obtain ⟨y,l⟩ := p e x q
  rw [h,decide_eq_true_eq] at l
  rw [stop,if_neg q,l];rfl

theorem both (h : Deterministic g) (p : Promise g full z) (d : Nat) (l : n≤2^d)
    (x : Fin n) :
    (Balanced.predict (time n full d) (fun j=>load g (raw (pins z) full d 0 x z j.val))=true
      ↔ Reach.Path g x z) ∧
    (detector.eventually (Alarm.row (program (pins z) full d 0 x (some z) 0) g)
      ↔ Reach.Path g x z) := by
  obtain ⟨f,b⟩ := function g h
  have a := supplied g f z b
  have e := valid g full z f p b
  rw [direct _ _ _ _ a e,decide_eq_true_eq,detects _ _ _ _ a e,and_self,
    position,reached g f z b]
  constructor
  · rintro ⟨v,w,_⟩;exact ⟨v,w⟩
  intro u
  obtain ⟨v,w,k⟩ := Reach.bounded.mp u
  exact ⟨v,w,Nat.le_trans k l⟩

theorem partialPaths (h : Deterministic g) (d : Nat) (l : n≤2^d) (x : Fin n) :
    Balanced.predict (time n false d) (fun j=>load g (raw (pins z) false d 0 x z j.val))=true ↔
      Reach.Path g x z :=
  (both g false z h (by intro e;contradiction) d l x).1

end Rule30.Complexity.Uniform.Route.Shared
