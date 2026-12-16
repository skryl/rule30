import Rule30.MovingReelSandLane

/-!
Exact ordinary cyclic tag semantics of the shifted marker. The
terminal unguarded part falls onto a genuine two-turn cycle.
-/
namespace Rule30.MovingReel.Sand
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (State Stops Machine)
open DoubleRelay.Bobbin.Track (shifted zero prior)

def live : State := (true,[false,true,false,false,false])
def start (u : Word) := DoubleRelay.Bobbin.Weave.start device.compile (state u false)
def time (u : Word) (n : Nat) := DoubleRelay.Bobbin.Weave.clock device.compile (state u false) (2*n)
def loaded (u : Word) := DoubleRelay.Bobbin.Weave.input (tape u false)

theorem settle (a : Bool) : device.state (state [] a) 2=live := by
  cases a <;> rfl

theorem repeats (k : Nat) : device.state live (2*k)=live := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Machine.advance,ih];rfl

theorem quiet (a : Bool) : ¬Stops device.compile (state [] a) := by
  rw [shifted device _ 2,settle,device.terminal]
  rintro ⟨k,h⟩
  exact prior device live (2*k) (by rw [repeats];decide +kernel) k (by omega) h

theorem outcome (u : Word) (a : Bool) :
    Stops device.compile (state u a) ↔ 2≤a.toNat+u.count true := by
  induction u generalizing a with
  | nil => exact iff_of_false (quiet _) (by cases a <;> decide)
  | cons b u ih =>
    rw [shifted device _ 2,result,List.count_cons]
    cases b
    · simpa using ih a
    cases a
    · simpa [Bool.toNat,Nat.add_comm] using ih true
    exact iff_of_true (zero payload _) (by simp [Bool.toNat];omega)

theorem source (u : Word) :
    Halts CTS.next CTS.halted (CTS.initial (DoubleRelay.Bobbin.Weave.program device.compile) (loaded u)) ↔
    2≤u.count true := by
  change Stops device.compile (state u false) ↔ _
  rw [outcome]
  simp

theorem table :
    (DoubleRelay.Bobbin.Weave.program device.compile).size=8 ∧
    ((DoubleRelay.Bobbin.Track.Shape.appendants payload).map List.length).sum=120 := by
  exact ⟨rfl,rfl⟩

theorem size (u : Word) : (loaded u).length=8*(9+9*4^u.length) := by
  rw [loaded,DoubleRelay.Bobbin.Weave.length,width]

theorem processed (a : Bool) {u : Word} (h : u.count true=a.toNat) (v : Word) :
    device.state (state (u++v) false) (2*u.length)=state v a := by
  suffices t : ∀p : Bool,p.toNat+u.count true=a.toNat →
      device.state (state (u++v) p) (2*u.length)=state v a from t false (by simpa using h)
  clear h
  induction u with
  | nil =>
    intro p e
    have q : p=a := by cases p <;> cases a <;> simp at e ⊢
    subst p;rfl
  | cons b u ih =>
    intro p e
    rw [List.count_cons] at e
    rw [List.cons_append,List.length_cons,Nat.mul_succ,Nat.add_comm _ 2,Machine.advance,result]
    have c : (p && b)=false := by
      cases p <;> cases b <;> cases a <;> simp [Bool.toNat] at e ⊢ <;> omega
    rw [c,if_neg (by decide)]
    apply ih
    cases p <;> cases b <;> simp [Bool.toNat] at e c ⊢ <;> omega

theorem visited (a : Bool) {u : Word} (h : u.count true=a.toNat) (v : Word) :
    iterateSource CTS.next (start (u++v)) (time (u++v) u.length)=
      DoubleRelay.Bobbin.Weave.start device.compile (state v a) := by
  rw [start,time,device.reached,processed a h]

end Rule30.MovingReel.Sand
