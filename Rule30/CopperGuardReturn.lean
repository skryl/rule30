import Rule30.CopperGuardOnset
import Rule30.CompassSirenNext
import Rule30.CopperFront

/-!
The tap one rank beyond the surviving end carries the earliest
disagreement. Clearance time in strobes is independent of the
appended word. The westbound pair continues on a flag and stops
on any ordinary output, including an empty appendant.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard

open Pulse (Word)
open Plan (Target)
open Queue (Panel body limit launch)
open Copper (pair lag site passage pulse)

def delay (j : Nat) (u : Word) := 2^(limit j u+1)-launch j u

variable (q : Panel) (j : Nat) (u v : Word)

theorem nextClear :
    let k := limit j u+1
    let x := q.deck j (u++v)
    let d := delay j u
    q.First x (q.clear k) d ∧
      q.after x d=q.stream (2^k*(body v/2+1)) := by
  dsimp only
  have a := Queue.range j u
  have e := Siren.addition j u v 1 (body v/2) (Queue.twice _).symm
  have l : 2^(limit j u+1)*(body v/2)<launch j (u++v) := by omega
  have f : launch j u<2^(limit j u+1) := by rw [Nat.pow_succ];omega
  have r : launch j (u++v)<2^(limit j u+1)*(body v/2+1) := by
    rw [Nat.mul_succ];omega
  have d : 2^(limit j u+1)*(body v/2+1)-launch j (u++v)=delay j u := by
    rw [Nat.mul_succ,delay];omega
  rw [←d]
  exact ⟨(Siren.nextClear q _ _ _ l r).1,by
    rw [Queue.Panel.deck,q.clock,Nat.add_sub_of_le (by omega)]⟩

theorem stamp :
    q.touch (q.after (q.deck j (u++flag)) (delay j u)) (limit j u+3) := by
  rw [(nextClear q j u flag).2,
    show 2^(limit j u+1)*(body flag/2+1)=2^(limit j u+3)*(2*155+1) by
      rw [show limit j u+3=limit j u+1+2 by omega,Nat.pow_add 2 (limit j u+1) 2,Nat.mul_assoc]
      exact congrArg (2^(limit j u+1)*·) (show body flag/2+1=2^2*(2*155+1) by decide)]
  exact q.tagged _ _

theorem ordinary (w : Word) :
    q.touch (q.after (q.deck j (u++encode w)) (delay j u)) (limit j u+1) := by
  have h : body (encode w)/2%2=0 := by
    cases w with
    | nil => rfl
    | cons b w => rw [first,body];simp [Bool.toNat];omega
  rw [(nextClear q j u (encode w)).2,
    show body (encode w)/2+1=2*(body (encode w)/4)+1 by omega]
  exact q.tagged _ _

theorem outputs (p : Target) (i : (target p).Phase) (b : Bool) :
    let v := if b then (target p).prog.rules i else []
    v=flag ∨ ∃ w, v=encode w := by
  cases b with
  | false => exact Or.inr ⟨[],rfl⟩
  | true =>
    change rule p i=flag ∨ ∃ w, rule p i=encode w
    unfold rule
    split
    · exact Or.inl rfl
    split
    · exact Or.inr ⟨[],rfl⟩
    split
    · exact Or.inl rfl
    exact Or.inr ⟨_,rfl⟩

theorem distinct (w : Word) : encode w ≠ flag := by
  cases w <;> intro h <;> cases h

theorem channel (h : v=flag ∨ ∃ w, v=encode w) :
    let k := limit j u+1
    let y := q.after (q.deck j (u++v)) (delay j u)
    (pair y q.source (q.distance k/2) ↔ v=flag) ∧
    (run y (lag q k) (site q k)=true ↔ v=flag) := by
  dsimp only
  rw [passage q _ _ (nextClear q j u v).1.2.1]
  rcases h with rfl|⟨w,rfl⟩
  · have h := stamp q j u
    rw [pulse q _ _ _ h (Or.inl (by omega)),(Copper.reach q _ (limit j u+1) _ h (by omega)).2.2.1]
    simp
  · have h := ordinary q j u w
    rw [pulse q _ _ _ h (Or.inr rfl),h.2]
    simp [distinct]

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
