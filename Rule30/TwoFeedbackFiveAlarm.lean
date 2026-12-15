import Rule30.TwoFeedbackFiveSeal

/-!
A fixed detector at sites −64 through 72. Every word of a given
length and every starting state use the same alarm date. A shorter
date is also certified whenever the finite tape passes a strip test.
-/
namespace Rule30.Two.Feedback.Five
open Recurrent Recurrent.Line Control Packet Routing.Op
open Wall (place stripe)

abbrev detector := Wall.detector

def turns (n : Nat) := 3*n+106
def delay (n : Nat) := 2048*turns n
def date (n : Nat) := 13*(turns n+delay n)+4

def strip (w : List Bool) (d : Nat) := load w (Seal.tape (Line.clock d stripe))

def seed (w : List Bool) (d : Nat) (s : State) : Row := fun i =>
  if i<0 then strip w d i else if i<8 then (packet s).testBit i.toNat else false

def placed (w : List Bool) (d : Nat) (s : State) :=
  place (seed w d s) (turns w.length+d)

def board (w : List Bool) (s : State) := placed w (delay w.length) s

theorem start (w : List Bool) (d : Nat) (s : State) :
    Live (seed w d s) w (Seal.tape (Line.clock d stripe)) s := by
  refine ⟨fun i h => if_pos h,?_⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

private theorem pins (w : List Bool) (d : Nat) :
    Pins (strip w d) (19*turns w.length+19*d) (load w (Seal.tape ground)) := by
  induction w with
  | nil =>
    have e := Dense.pins Seal.safe (Pad.preserve_clock (command_word d stripe) 41)
    rw [show Seal.codes.length=65 by decide,← Nat.add_assoc] at e
    exact e
  | cons b w ih =>
    rw [List.length_cons,show 19*turns (w.length+1)+19*d=
      19*(commands b).length+(19*turns w.length+19*d) by
        rw [show (commands b).length=3 by rfl];unfold turns;omega]
    exact Dense.pins (safe b) ih

private theorem tail (w : List Bool) : Tail (load w (Seal.tape ground)) (turns w.length) := by
  induction w with
  | nil =>
    have e := Dense.tail Seal.safe (clock_tail (y:=ground) (n:=0) (fun _ _ => rfl) 41)
    rw [show Seal.codes.length=65 by decide] at e
    exact e
  | cons b w ih =>
    rw [List.length_cons,show turns (w.length+1)=turns w.length+(commands b).length by
        rw [show (commands b).length=3 by rfl];unfold turns;omega]
    exact Dense.tail (safe b) ih

theorem exterior (w : List Bool) (d : Nat) : Pad.Fixed (strip w d) (turns w.length+d) := by
  induction w with
  | nil =>
    have e := Dense.fixed Seal.safe (Pad.pull_clock (Parity.clock_tail_stripe d) 41)
    rw [show Seal.codes.length=65 by decide,show d+41+65=turns [].length+d by
      simp [turns];omega] at e
    exact e
  | cons b w ih =>
    rw [List.length_cons,show turns (w.length+1)+d=turns w.length+d+(commands b).length by
        rw [show (commands b).length=3 by rfl];unfold turns;omega]
    exact Dense.fixed (safe b) ih

theorem guarded (w : List Bool) :
    Guard.Clear (strip w (delay w.length)) (turns w.length) (delay w.length) :=
  Guard.far (pins _ _) (tail _) (by unfold delay turns;omega) (by unfold delay;omega)

private theorem finish {r : Row} {d : Nat} {b : Bool}
    (a : At r (Line.clock d stripe) (Feedback.packet b)) (u : d%8=0) (t : Nat) :
    detector.fires (run (place r d) t) ↔ t=13*d+4 ∧ b=false := by
  by_cases e : t<13*d
  · exact iff_of_false (Wall.aligned a.base e) (by omega)
  have g : run (place r d) (13*d)=frame r d := by
    funext i
    unfold place frame
    rw [translate]
  have v := a.skip
  have f : Recurrent.advance (Feedback.packet b) d=Feedback.packet b := by
    apply Fin.ext
    change ((Feedback.packet b).val+d)%8=_
    omega
  rw [f] at v
  rw [show t=13*d+(t-13*d) by omega,run_add,g,Wall.exact_time v]
  exact and_congr (by omega) Iff.rfl

theorem pulseAt (w : List Bool) (d : Nat) (s : State) (t : Nat)
    (a : Guard.Clear (strip w d) (turns w.length) d) (u : d%8=0) :
    detector.fires (run (placed w d s) t) ↔ t=13*(turns w.length+d)+4 ∧ eval w s=0 := by
  have g := start w d s
  by_cases e : t<13*turns w.length
  · exact iff_of_false (a.silent g.base (by omega)) (by omega)
  have q := Seal.transfer g.finish
  rw [← frame_add,← turns] at q
  have h : run (placed w d s) (13*turns w.length) =
      place (frame (seed w d s) (turns w.length)) d := by
    funext i
    unfold placed place frame
    rw [translate]
    congr 1
    omega
  rw [show t=13*turns w.length+(t-13*turns w.length) by omega,run_add,h,
    finish q u]
  exact and_congr (by omega) (by simp)

theorem pulse (w : List Bool) (s : State) (t : Nat) :
    detector.fires (run (board w s) t) ↔ t=date w.length ∧ eval w s=0 :=
  pulseAt w _ s t (guarded w) (by unfold delay;omega)

theorem eventually (w : List Bool) (s : State) :
    detector.eventually (board w s) ↔ eval w s=0 := by
  simp only [Detector.eventually,pulse,exists_eq_left]

end Rule30.Two.Feedback.Five
