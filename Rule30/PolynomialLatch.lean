import Rule30.ClockReceiver
import Rule30.Diophantine

/-!
The same eight fixed sites can announce the zero and nonzero cases
of any integer polynomial. Once programmed, the autonomous orbit
reports its answer every 17 ticks. The final theorem quantifies over
separate initial configurations, one per proposed witness.
-/
namespace Rule30.ClockLatch
open Packet CountRail
open Weighted (Op Q cells pad)
open Countdown (tick)
open Polynomial (Expr Inputs)

def padded (u : List Op) := u++List.replicate 32 pad

variable {q : Q} {u : List Op} {n : Nat} {h : Int}

theorem wait32 (e : Square.finish u q=2) :
    Square.finish (padded u) q=2 ∧ beats (padded u) q=beats u q+32 ∧
    cells (padded u)=cells u+640 := by
  obtain ⟨f,t,c⟩ := Square.append u (List.replicate 32 pad) q
  rw [e,(ZeroTest.waits 32).1] at f
  rw [e,(ZeroTest.waits 32).2.1,ticks,ticks] at t
  rw [(ZeroTest.waits 32).2.2] at c
  unfold padded
  exact ⟨f,by omega,c⟩

theorem evaluate (e : Square.finish u q=2) (m : Nat)
    (count : (beats u q : Int)=32*↑m+3*h) (nonneg : 0≤h) (a : Bool) (t : Nat) :
    (alarm a).fires (run (row (m+1) q (padded u)) t) ↔
      tick (m+1)+21≤t ∧ (t-(tick (m+1)+21))%17=0 ∧ decide (h≠0)=a := by
  obtain ⟨f,d,_⟩ := wait32 e
  have g : beats (padded u) q=32*(m+1) ∨ 32*(m+1)+3≤beats (padded u) q := by omega
  rw [reports (show Space (padded u) from add_space _) f g,result,d,
    decide_eq_decide.mpr (show beats u q+32≠32*(m+1) ↔ h≠0 by omega)]

def check (u : List Op) : Job := ⟨ZeroTest.slot u.length+1,1,padded (ZeroTest.packets u)⟩

def first (n : Nat) := tick (ZeroTest.slot n+1)+21

theorem monitor (e : Square.Effect u 1 1 n h) (nonneg : 0≤h) (a : Bool) (t : Nat) :
    (alarm a).fires (run (check u).seed t) ↔
      first n≤t ∧ (t-first n)%17=0 ∧ decide (h≠0)=a := by
  obtain ⟨f,_,c⟩ := ZeroTest.padded e
  simp only [check,Job.seed,e.length]
  exact evaluate f _ c nonneg a t

theorem verifies (e : Square.Effect u 1 1 n h) (nonneg : 0≤h) (a : Bool) :
    (alarm a).eventually (check u).seed ↔ decide (h≠0)=a := by
  constructor
  · rintro ⟨t,z⟩
    exact ((monitor e nonneg a t).mp z).2.2
  intro v
  exact ⟨first n,(monitor e nonneg a _).mpr ⟨Nat.le_refl _,by simp,v⟩⟩

theorem receiver (n : Nat) (q q' : Q) (u v : List Op) (i : Int) (hi : i<start n+67) :
    row n q u i=row n q' v i := by
  by_cases leftOf : i<start n
  · rw [row,row,(Countdown.exterior _ _ _ _).1 _ leftOf,
      (Countdown.exterior _ _ _ _).1 _ leftOf]
  have f := prepared n q u
  have g := prepared n q' v
  have a := f.clock.append f.program.guarded
  have b := g.clock.append g.program.guarded
  have k : (i-start n).toNat<27+40 := by omega
  have e := (a _ k).symm.trans (b _ k)
  rw [show 1-↑(tick n)+↑(i-start n).toNat=i by unfold start at *;omega] at e
  exact e

def test (w : Inputs) (p : Expr) := check (Polynomial.square w p)

theorem polynomial (w : Inputs) (p : Expr) (a : Bool) (t : Nat) :
    let n := Polynomial.size w (Polynomial.squared p)
    (alarm a).fires (run (test w p).seed t) ↔
      first n≤t ∧ (t-first n)%17=0 ∧ decide (Polynomial.eval w p≠0)=a := by
  have e : Square.Effect (Polynomial.square w p) 1 1
      (Polynomial.size w (Polynomial.squared p)) (Polynomial.eval w p*Polynomial.eval w p) :=
    Polynomial.square_ok w p 1
  rw [test,monitor e (Polynomial.nonneg _),decide_eq_decide.mpr
    (not_congr (Polynomial.zero _))]

theorem classifies (w : Inputs) (p : Expr) (a : Bool) :
    (alarm a).eventually (test w p).seed ↔ decide (Polynomial.eval w p≠0)=a := by
  constructor
  · rintro ⟨t,h⟩
    exact ((polynomial w p a t).mp h).2.2
  intro h
  exact ⟨first (Polynomial.size w (Polynomial.squared p)),
    (polynomial w p a _).mpr ⟨Nat.le_refl _,by simp,h⟩⟩

theorem zero (input : List Bool → Inputs) (p : Expr) (w : List Bool) :
    (alarm false).eventually ((encoding (fun z => test (input z) p)).row w) ↔
      Polynomial.eval (input w) p=0 := by
  rw [seed_eq,classifies]
  simp

theorem same_receiver {w w' : Inputs} (p : Expr)
    (same : Polynomial.lengths w=Polynomial.lengths w') (i : Int)
    (hi : i<start (test w p).slot+67) :
    (test w p).seed i=(test w' p).seed i := by
  have e : (test w p).slot=(test w' p).slot := by
    have a := (Polynomial.square_ok w p 1).length
    have b := (Polynomial.square_ok w' p 1).length
    simp only [test,check,a,b,Polynomial.size,same]
  rw [Job.seed,Job.seed,←e]
  exact receiver _ _ _ _ _ i hi

def signed (b : Bool) : Balance.Sign := if b then .pos else .neg

def balance := encoding (fun w => check (Square.program (w.map signed)))

private theorem sign_count (w : List Bool) :
    (w.map signed).count .pos=w.count true ∧ (w.map signed).count .neg=w.count false := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [signed,List.count_cons,ih.1,ih.2] at *

theorem counts (w : List Bool) : (alarm false).eventually (balance.row w) ↔
    w.count true=w.count false := by
  let v := w.map signed
  rw [balance,seed_eq,verifies (Square.program_effect v) (by omega)]
  have z := Square.score_zero v
  rw [show v=w.map signed by rfl,(sign_count w).1,(sign_count w).2] at z
  rw [decide_eq_false_iff_not,←z]
  unfold v
  omega

theorem natural (xs : List Nat) (p : Expr) :
    (alarm false).eventually (test (Diophantine.unary xs) p).seed ↔
      Diophantine.value xs p=0 := by
  rw [classifies,Diophantine.interpret]
  simp

/-- The witness ranges over different rows. No search on one orbit is asserted. -/
theorem reduction {R : Nat → Prop} {p : Expr} {k : Nat}
    (rep : Diophantine.Represents R p k) (x : Nat) :
    R x ↔ ∃ ys : List Nat, ys.length=k ∧
      (alarm false).eventually (test (Diophantine.unary (x::ys)) p).seed := by
  simp only [rep x,natural]

end Rule30.ClockLatch
