import Rule30.CopperReturn

/-! Compare outputs at the same rank, with the same surviving
word and panel, beginning on their respective append rows. The
first differing ray is permanent through every ordinary tick. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (Panel body limit launch)
open Siren (flag encode)
open Ruler (frame)

def edge : Word → Nat
  | [] => 2
  | b::_ => if b then 1 else 4

theorem digit (w : Word) :
    body flag%2^edge w=body (encode w)%2^edge w ∧
    body flag/2^edge w%2≠body (encode w)/2^edge w%2 := by
  cases w with
  | nil => decide
  | cons b w =>
    rw [Siren.first,show body flag=2484 from rfl,body,body,body,body]
    cases b <;> simp [edge,Bool.toNat] <;> omega

variable (q : Panel) (j : Nat) (u : Word)

theorem digits (v : Word) (h : Nat) :
    launch j (u++v)=
      launch j u+2^limit j u*(body v%2^h)+2^(limit j u+h)*(body v/2^h) := by
  rw [Queue.added,Nat.pow_add,Nat.mul_assoc,Nat.add_assoc,←Nat.mul_add,
    Nat.mod_add_div,Nat.add_comm]

theorem different (v w : Word) (h : Nat)
    (a : body v%2^h=body w%2^h)
    (b : body v/2^h%2≠body w/2^h%2) :
    Rightmost (q.deck j (u++v)) (q.deck j (u++w)) (q.tap (limit j u+h)) := by
  rw [Queue.Panel.deck,Queue.Panel.deck,digits j u v h,digits j u w h,a]
  constructor
  · rw [q.stride,q.stride]
    by_cases e : body v/2^h%2=1
    · rw [decide_eq_true e,decide_eq_false (show ¬body w/2^h%2=1 by omega)]
      simp
    rw [decide_eq_false e,decide_eq_true (show body w/2^h%2=1 by omega)]
    simp
  intro i l
  rw [q.periodic _ _ _ i l,q.periodic _ _ _ i l]

theorem sharp (w : Word) (t : Nat) :
    Rightmost (frame (q.deck j (u++flag)) t) (frame (q.deck j (u++encode w)) t)
      (q.tap (limit j u+edge w)) :=
  Ruler.front (different q j u _ _ _ (digit w).1 (digit w).2) t

theorem sameWait (w : Word) :
    delay j u flag=delay j u (encode (false::w)) := by
  have z := (digit (false::w)).1
  change body flag%16=body (encode (false::w))%16 at z
  unfold delay ear
  rw [digits j u flag 4,digits j u (encode (false::w)) 4,
    Nat.mul_succ (2^(limit j u+4)) (body flag/16),
    Nat.mul_succ (2^(limit j u+4)) (body (encode (false::w))/16)]
  rw [show 2^4=16 from rfl,z]
  omega

end Rule30.Copper
