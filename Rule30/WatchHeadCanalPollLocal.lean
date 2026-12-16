import Rule30.WatchHeadCanalPollRoute

/-! On the source station itself the four outcomes need only
agree on 01. Their longer tails need not be equal. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll
open Repetition (vote Follows)

variable {a b c : Bool} {d : Int} {y : Nat → Row} {x : Row}

private def contact (_t z : Nat) := (z%2==1)

set_option Elab.async false
set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem test : ∀ a b c : Bool, (if vote a b c then
    inspect contact 156 11 (word a b c) else true)=true := by decide +kernel

theorem Input.localFirst (u : Input (y 0) d a b c) (f : Follows y (d+60))
    (v : vote a b c=true) :
    hit (y 156) d ∧ ∀ t<156, ¬hit (y t) d := by
  have q := test a b c
  rw [if_pos v] at q
  obtain ⟨h,z,k,e⟩ := inspected q d
  have l : ∀ i ≤ d+60+228, y 0 i=lay d 11 (word a b c) i :=
    fun i h => (u i (by omega)).trans (stand d a b c i (by omega))
  constructor
  · have s (i : Int) (q : i≤d+1) : y 156 i=lay d (11+156) z i := by
      have w := f.replay (s:=0) l 156 i (by omega)
      rwa [Nat.zero_add,e] at w
    rw [hit,s _ (by omega),s _ (by omega),top,(lower d _ z).current]
    rw [contact,beq_iff_eq] at k
    exact ⟨by decide,by rw [Nat.testBit_zero];simp [k]⟩
  intro t q
  have j := f.clear (s:=0) l (h.1 t q).2 (by omega)
  rwa [Nat.zero_add] at j

theorem Input.arrive (u : Input x d a b c) (v : vote a b c=true) (n : Nat) :
    First x (d-41*↑n) (156+129*n) := by
  cases n with
  | zero =>
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero]
    exact Input.localFirst (y:=run x) u (Repetition.ordinary _ _) v
  | succ n =>
    rw [show 156+129*(n+1)=285+129*n by omega]
    exact (Input.send (y:=run x) u (Repetition.ordinary _ _) v n).first

theorem Input.closed (u : Input x d a b c)
    (v : vote a b c=false) (m : (a || b || c)=true) : Off x d :=
  Input.block (y:=run x) u (Repetition.ordinary _ _) v m

theorem quiet (d : Int) (v : vote a b c=false) : Off (row d a b c) d := by
  cases h : a || b || c with
  | true => exact (ready d _ _ _).closed v h
  | false =>
    simp only [Bool.or_eq_false_iff] at h
    rw [h.1.1,h.1.2,h.2,untouched]
    exact calm _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll
