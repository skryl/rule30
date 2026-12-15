import Rule30.DoubleTapePentWatchBoard

/-! Every query bit may be supplied at its fixed pin. The same row
can be used for every replacement sequence on a fixed enable schedule. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


def start (v : Bits) (x : Row) : Nat → Row
  | 0 => x
  | i+1 => resume (start v x i) (v i)

def drive (v : Bits) (x : Row) (t : Nat) : Row :=
  let i := t/19698
  let r := t%19698
  if r<13665 then run (start v x i) r
  else run (checkpoint (start v x i) (v i)) (r-13665)

theorem stable (e u v : Bits) (q : State) (i : Nat) :
    Ready e u i (start v (row (code e u) q) i) (state (code e v) q i) := by
  induction i with
  | zero => exact Stream.start _ _
  | succ i ih =>
    rw [start,step]
    have a : (code e v i).action= (literal (v i)).next := funext (ask_action _ _)
    rw [a]
    exact ih.next (v i)

theorem driven (e u v : Bits) (q : State) (t : Nat) :
    alarm.fires (drive v (row (code e u) q) t) ↔
    alarm.fires (run (row (code e v) q) t) := by
  rw [report]
  have h := stable e u v q (t/19698)
  unfold drive
  dsimp only
  split
  · rename_i l
    rw [h.early l]
    constructor
    · rintro ⟨a,d⟩
      exact ⟨_,by omega,d⟩
    rintro ⟨i,w,j⟩
    rw [show t/19698=i by omega]
    exact ⟨by omega,j⟩
  exact iff_of_false (h.late _ (by omega))
    (by rintro ⟨i,w,_⟩;omega)

theorem supplied (v : Bits) (x : Row) (i : Nat) :
    drive v x (19698*i+13665) (-249)=v i := by
  simp only [drive,show (19698*i+13665)/19698=i by omega,
    show (19698*i+13665)%19698=13665 by omega,if_neg (Nat.lt_irrefl _),
    Nat.sub_self]
  rw [run,checkpoint,Word.write,if_pos rfl]

theorem live (v : Bits) (x : Row) (i : Nat) {j : Int} (n : j≠ -249) :
    drive v x (19698*i+13665) j=run (start v x i) 13665 j := by
  simp only [drive,show (19698*i+13665)/19698=i by omega,
    show (19698*i+13665)%19698=13665 by omega,if_neg (Nat.lt_irrefl _),
    Nat.sub_self]
  rw [run,checkpoint,Word.write,if_neg n,←run_add]

open Two
open Reach.First.Global (stages)
def board (b : Bool) := row (code (Flow.marked stages) (fun _ => false)) (Circuit.request b)
def pins {m : Nat} (p : Ray.Table m) (s : Ray.State m) (i : Nat) :=
  Barrington.read (Barrington.Uniform.values p s) (Flow.pin stages i)

theorem issues {m : Nat} (p : Ray.Table m) (s : Ray.State m) (b : Bool) (t : Nat) :
    alarm.fires (drive (pins p s) (board b) t) ↔
      ∃ d,t=date stages d ∧ (Universal.ready p s d ↔ b=true) := by
  rw [board,driven]
  exact exact_time p s b t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
