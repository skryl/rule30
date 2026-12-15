import Rule30.DoubleRelayAltRead

/-!
The number of remaining reversals is determined by the amount
on the launch. XOR with its parity is invariant until the screen.
-/
namespace Rule30.Two.RelayAlt
open Loop (up gap slots base span)
open Feedback.Wall
open Choice (board center)

def odd (n : Nat) := decide (n%2=1)

theorem odd_succ (n : Nat) : odd (n+1)=(!odd n) := by
  apply Bool.eq_iff_iff.mpr;simp [odd];omega

namespace Stage

def turns : Stage → Nat
  | .pair x y => gap x y-1
  | .collect r u | .out r u | .back r u => r+u
  | .give r u => r+u+1
  | .move 0 u => u
  | .move (r+1) u => r+u+2

def side : Stage → Bool → Bool
  | .pair x y,g => if x=y then g ^^ odd x else decide (y<x)
  | _,g => g

def final (a : Stage) (g : Bool) := a.side g ^^ odd a.turns

theorem parity (a : Stage) (h : 0<a.left) : odd a.next.turns=(odd a.turns ^^ a.turn) := by
  have p := (not_congr (active a)).mp (by omega)
  cases a with
  | give r u =>
    cases r with
    | zero => simp [turn,next,turns,odd_succ]
    | succ r =>
      simp only [turn,next,turns,Bool.xor_false,show r+1+u+1=r+u+2 by omega]
  | pair x y =>
    cases x <;> cases y <;> simp [turn,next,turns,gap] at * <;> congr 1 <;> omega
  | collect r u | out r u | back r u | move r u =>
    cases r with
    | zero => cases u <;> simp [turn,next,turns] at * <;> congr 1 <;> omega
    | succ r => simp [turn,next,turns] <;> congr 1 <;> omega

theorem side_step (a : Stage) (g : Bool) (h : 0<a.left) :
    a.next.side (a.pick g)=(a.side g ^^ a.turn) := by
  have p := (not_congr (active a)).mp (by omega)
  cases a with
  | pair x y =>
    cases x <;> cases y <;> cases g <;> simp [side,pick,turn,next,Choice.select,odd_succ] at *
  | collect r | out r | back r | move r | give r => cases r <;> rfl

theorem final_next (a : Stage) (g : Bool) (h : 0<a.left) :
    a.next.final (a.pick g)=a.final g := by
  rw [final,final,parity _ h,side_step _ _ h]
  cases a.side g <;> cases odd a.turns <;> cases a.turn <;> rfl

theorem empty (a : Stage) (g : Bool) (h : a.left=0) : a.final g=g := by
  rcases a.active.mp h with rfl|rfl <;> cases g <;> rfl

end Stage

variable {r : Row} {n d pad : Nat} {a : Stage} {g : Bool}

theorem Ready.alarm (v : Ready r n d a g pad) (t : Nat) :
    detector.fires (run (board r n pad) t) ↔ t=Choice.time n pad ∧ a.final g=false := by
  induction n generalizing r a g t with
  | zero =>
    rw [v.tape.terminal,Stage.empty _ _ v.size.symm];simp [Choice.time,Choice.distance]
  | succ n ih =>
    by_cases h : t<1040
    · exact iff_of_false (v.tape.early (by omega)) (by rw [Choice.later];omega)
    rw [show t=1040+(t-1040) by omega,run_add,Choice.turn,ih v.next,
      Stage.final_next _ _ (by rw [← v.size];omega),Choice.later]
    exact and_congr (by omega) Iff.rfl

def result (x y : Nat) (g : Bool) := (Stage.pair x y).final g

theorem pulse (x y : Nat) (g : Bool) (t : Nat) :
    detector.fires (run (encoding.row (Feedback.input x y g)) t) ↔
      t=13*extent x y+4 ∧ result x y g=false := by
  have v : Ready (RelayTrack.seed Stage.mask (up x y) (up y x) g) (slots x y) (gap x y)
      (.pair x y) g (padding x y) := ⟨rfl,RelayTrack.compiled _ _ _ _⟩
  rw [launch];exact v.alarm t

theorem classification (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) ((Stage.pair x y).source g) ↔
      (if x=y then g=odd x else decide (y<x)=odd (gap x y-1)) := by
  simp only [correct,Detector.eventually,pulse,exists_eq_left,result,Stage.final,Stage.side,Stage.turns]
  split
  · rename_i e;subst y
    simp [gap,odd]
  simp

end Rule30.Two.RelayAlt
