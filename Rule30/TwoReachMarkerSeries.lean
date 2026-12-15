import Rule30.TwoReachMarkerTape

/-!
The previous reply is the next entry selector. At every job
the two observed sites give the selected zero date and the
new decision bit. The proof holds on the same uninterrupted orbit
for all jobs, including jobs with unboundedly increasing widths.
-/
namespace Rule30.Two.Reach.Marker.Series
open Feedback.Five (State eval compose packet)
open Feedback.Five.Serial (Input words)
open Recurrent (frame)

def board (a : Bool) (f : Tape) (v : Bool) := Marker.input a (input f) (pack v true)
def offset (f : Tape) (j n : Nat) := boundary f j+duration n
def atCommand (a : Bool) (f : Tape) (v : Bool) (k : Nat) :=
  frame (board a f v) (3*position a k)
def sample (a : Bool) (f : Tape) (v : Bool) (j n : Nat) :=
  atCommand a f v (offset f j n)

theorem coordinates (a : Bool) (f : Tape) (v : Bool) (k : Nat) (i : Int) :
    atCommand a f v k i=run (board a f v) (time a k) (site a k+i) := by
  unfold atCommand frame time site
  congr 1 <;> omega

theorem markers (a : Bool) (f : Tape) (v : Bool) (j k : Nat) (h : k<duration (f j).width) :
    atCommand a f v (boundary f j+k) (-1)=true ↔ k=5*(f j).x+2 ∨ k=5*(f j).y+3 := by
  have e := (visit a (input f) (pack v true) (boundary f j+k)).1
  rw [pin f j k h] at e
  rw [atCommand,board,e,feed,decide_eq_true_eq]
  rfl

theorem snapshot (a : Bool) (f : Tape) (v : Bool) (j n : Nat) (h : n≤(f j).width) :
    Packet.Has (sample a f v j n) 0 8
      (packet (level (mode f v j) (f j).x (f j).y n)) := by
  have e := (visit a (input f) (pack v true) (boundary f j+duration n)).2
  rw [phase f v j n h] at e
  exact e

theorem output (a : Bool) (f : Tape) (v : Bool) (j n : Nat) (h : n≤(f j).width) :
    let z := sample a f v j n
    z 7=ready (mode f v j) (f j).x (f j).y n ∧
      (z 7=true → z 4=mode f v (j+1)) := by
  have u := snapshot a f v j n h
  have c := (u 7 (by decide)).symm
  have d := (u 4 (by decide)).symm
  rw [show (0:Int)+↑(7:Nat)=7 by rfl] at c
  rw [show (0:Int)+↑(4:Nat)=4 by rfl] at d
  dsimp only
  rw [c,d]
  exact physical _ _ _ _

theorem recovered (a : Bool) (f : Tape) (v : Bool) (j : Nat) :
    let z := sample a f v j (f j).width
    z 7=true ∧ z 4=mode f v (j+1) := by
  have h := output a f v j (f j).width (Nat.le_refl _)
  have b := (f j).left
  have c := (f j).right
  have d : ready (mode f v j) (f j).x (f j).y (f j).width=true := by
    unfold ready limit
    split <;> exact decide_eq_true (by omega)
  exact ⟨h.1.trans d,h.2 (h.1.trans d)⟩

theorem selects (a : Bool) (f : Tape) (v : Bool) (j n : Nat) (h : n≤(f (j+1)).width) :
    let b := sample a f v j (f j).width 4
    let u := f (j+1)
    let z := sample a f v (j+1) n
    let s := Source.runPairs (Source.start b u.x u.y) n
    (z 7=true ↔ limit b u.x u.y<n) ∧ (z 7=true ∧ z 4=true ↔ stopped Source.table s) := by
  dsimp only
  rw [(recovered a f v j).2]
  obtain ⟨p,q⟩ := output a f v (j+1) n h
  refine ⟨by rw [p,ready,decide_eq_true_eq],?_⟩
  rw [Source.halt,←p]
  exact and_congr_right (fun e => by rw [q e];rfl)

theorem alternate (f : Tape) (v : Bool) (j : Nat) : mode f (!v) j=(!mode f v j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [mode,mode,ih,Job.act,Job.act,verdict,verdict]
    cases mode f v j <;> cases decide ((f j).y<(f j).x) <;> rfl

end Rule30.Two.Reach.Marker.Series
