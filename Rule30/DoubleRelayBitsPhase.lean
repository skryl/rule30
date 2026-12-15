import Rule30.DoubleRelayBitsView

/-!
The number of remaining reversals is determined by the amount
on the launch. XOR with its parity is invariant until the screen.
-/
namespace Rule30.Two.RelayBits
open RelayAlt (odd odd_succ)
open Feedback.Wall
open Choice (board center)

namespace Stage

def side : Stage → Bool → Bool
  | .pair x y,g => if x=y then g ^^ odd x else decide (y<x)
  | _,g => g

def final (a : Stage) (g : Bool) := a.side g ^^ parity a.magnitude

theorem Later.side {a : Stage} (p : Later a) (u : Bool) : a.side u=u := by
  cases a <;> first | rfl | exact False.elim (p _ _ rfl)

theorem parity_next (a : Stage) (h : 0<a.left) :
    parity a.next.magnitude=(parity a.magnitude ^^ a.turn) := by
  have p := (not_congr (active a)).mp (by omega)
  cases a with
  | pair x y =>
    rcases x with _|(_|x) <;> rcases y with _|(_|y) <;>
      simp [turn,next,magnitude,gap] at * <;> congr 1 <;> omega
  | collect r u =>
    cases r
    · rw [next,entry_group _ (by omega),magnitude];simp [turn]
    simp [turn,next,magnitude];congr 1;omega
  | second r u =>
    cases r with
    | zero =>
      cases u with
      | zero => simp [turn,next,magnitude,one,show parity 0=false by rw [parity,if_pos (by decide)]]
      | succ u =>
        rw [next,entry_group _ (by omega),magnitude,unequal _ (by omega)]
        simp [turn]
    | succ r => simp [turn,next,magnitude];congr 1;omega
  | restore k =>
    cases k with
    | zero => simp [next,magnitude,turn];exact (even 1).symm
    | succ k => simp [next,magnitude,turn]
  | back r u =>
    cases r with
    | zero =>
      rw [next,entry_group _ (by omega),magnitude,even];simp [turn]
    | succ r => simp [next,magnitude,turn];congr 1;omega
  | beginE k | beginO k | scanE k | scanO k =>
    cases k <;> simp [next,magnitude,turn] <;> congr 1 <;> omega
  | done => contradiction

theorem side_step (a : Stage) (g : Bool) (h : 0<a.left) :
    a.next.side (a.pick g)=(a.side g ^^ a.turn) := by
  have p := (not_congr (active a)).mp (by omega)
  by_cases q : ∃ x y, a=pair x y
  · obtain ⟨x,y,rfl⟩ := q
    rcases x with _|(_|x) <;> rcases y with _|(_|y) <;> cases g <;>
      simp [side,pick,turn,next,Choice.select,odd_succ] at *
  have l : Later a := fun i j e => q ⟨i,j,e⟩
  rw [l.next.side,l.side]
  cases a <;> first | rfl | exact False.elim (l _ _ rfl)

theorem final_next (a : Stage) (g : Bool) (h : 0<a.left) :
    a.next.final (a.pick g)=a.final g := by
  rw [final,final,parity_next _ h,side_step _ _ h]
  cases a.side g <;> cases parity a.magnitude <;> cases a.turn <;> rfl

theorem terminal_bit (a : Stage) (g : Bool) (h : a.left=0) : a.final g=g := by
  have p : parity 0=false := by rw [parity,if_pos (by decide)]
  rcases a.active.mp h with rfl|rfl <;> simp [final,side,magnitude,gap,odd,p]

end Stage

variable {r : Row} {n d pad : Nat} {a : Stage} {g : Bool}

theorem Ready.alarm (v : Ready r n d a g pad) (t : Nat) :
    detector.fires (run (board r n pad) t) ↔ t=Choice.time n pad ∧ a.final g=false := by
  induction n generalizing r a g t with
  | zero =>
    rw [v.tape.terminal,Stage.terminal_bit _ _ v.size.symm];simp [Choice.time,Choice.distance]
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
      (if x=y then g=odd x else decide (y<x)=parity (gap x y)) := by
  simp only [correct,Detector.eventually,pulse,exists_eq_left,result,Stage.final,Stage.side,Stage.magnitude]
  split
  · rename_i e;subst y
    simp [gap,odd,show parity 0=false by rw [parity,if_pos (by decide)]]
  simp

end Rule30.Two.RelayBits
