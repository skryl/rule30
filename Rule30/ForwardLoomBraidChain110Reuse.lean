import Rule30.ForwardLoomBraidChain110Period

/-! Reuse the answer as A. A diagnostic version overwrites B and C
in every round, preserving the programmed input bits up to each write.
The ordinary orbit is the special case with no change. -/
namespace Rule30.ForwardLoom.Braid.Chain110
open Routing.Op (LeftEq)
open Scan (rule110)

def diagnostic (p q : Plan) (a : Bool) (e : Row) : Nat → Row
  | 0 => p.seed a e
  | k+1 =>
    let x := diagnostic p q a e k
    altered x (x 11) (q.b k) (q.c k)

theorem everyRound (p q : Plan) (a : Bool) (e : Row) (k : Nat) :
    let x := diagnostic p q a e k
    LeftEq x (p.deck k) ∧ Holds x (q.value a 0 k) := by
  induction k with
  | zero =>
    refine ⟨fun i l => if_pos l,?_⟩
    intro i l
    simp [Plan.seed,diagnostic,Plan.value,show ¬((i:Int)<0) by omega,show (i:Int)<12 by omega]
  | succ k ih =>
    obtain ⟨l,h⟩ := ih
    have t := (substitute (b:=p.b k) (c:=p.c k) (l.trans (installed p k)) h
      (q.value a 0 k) (q.b k) (q.c k)).2.2.2
    dsimp only
    rw [diagnostic,h.pin,Plan.value,Nat.zero_add]
    exact t

theorem readPins (p q : Plan) (a : Bool) (e : Row) (k : Nat) :
    let x := diagnostic p q a e k
    x 11=q.value a 0 k ∧ run x 9 1=p.b k ∧
    run (edit (run x 9) 1 (q.b k)) 12 (-9)=p.c k ∧
    diagnostic p q a e (k+1) 11=rule110 (x 11) (q.b k) (q.c k) := by
  obtain ⟨l,h⟩ := everyRound p q a e k
  obtain ⟨f,g,r,_,z⟩ := substitute (b:=p.b k) (c:=p.c k) (l.trans (installed p k)) h
    (q.value a 0 k) (q.b k) (q.c k)
  rw [unchanged f] at g
  rw [twoPins,unchanged f] at r
  dsimp only
  rw [diagnostic,f]
  exact ⟨rfl,g,r,z.pin⟩

def cycle : Plan := ⟨fun _ => true,fun _ => true⟩

theorem repeats : Periodic cycle 0 1 := ⟨by decide,fun _ _ => ⟨rfl,rfl⟩⟩

theorem alternate (a : Bool) (n k : Nat) :
    cycle.value a n (2*k)=a ∧ cycle.value a n (2*k+1)=(!a) := by
  have h (b : Bool) : rule110 b true true=(!b) := by cases b <;> decide
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Plan.value]
    exact ⟨True.intro,h a⟩
  | succ k ih =>
    have z : cycle.value a n (2*(k+1))=a := by
      rw [show 2*(k+1)=2*k+1+1 by omega,Plan.value,ih.2]
      exact (h (!a)).trans (Bool.not_not a)
    exact ⟨z,by rw [Plan.value,z];exact h a⟩

theorem retained (a : Bool) (e : Row) (k n : Nat) (u v w : Bool) :
    let x := altered (atTurn (cycle.seed a e) k) u v w
    atTurn x (2*n) 11=rule110 u v w ∧ atTurn x (2*n+1) 11=(!rule110 u v w) := by
  obtain ⟨f,g⟩ := alternate (rule110 u v w) (k+1) n
  exact ⟨(cycle.replaced a e k (2*n) u v w).2.pin.trans f,
    (cycle.replaced a e k (2*n+1) u v w).2.pin.trans g⟩

end Rule30.ForwardLoom.Braid.Chain110
