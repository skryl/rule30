import Rule30.MovingReelRecastCompiler

/-!
The same contact can be identified for every false-half register of
a nonhalting source. The moving Queue samples below belong to a
different Rule 30 row. There is no transfer between these two rows.
-/
namespace Rule30.MovingReel.Recast
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Coupler.Beacon (cell highOnly advance watch reading Fires)
set_option maxRecDepth 7000
set_option maxHeartbeats 520000

variable {α : Type} (a : DoubleRelay.Bobbin.Track.Alphabet α)
variable {u v w P : Word} {k h r i : Nat}

theorem equivalent (u : Word) (r : Nat) :
    detector.eventually (row u r) ↔ detector.eventually (Ballot.startAt u r) := by
  by_cases p : 0<u.length
  · obtain ⟨h,e⟩ := Ballot.existsRank p
    have y := Ballot.chosen r e
    rw [row,next _ e]
    exact (Ballot.result _ _ _).2.2.correct.trans y.2.2.2.correct.symm
  rw [show u=[] from List.eq_nil_of_length_eq_zero (by omega)]
  have g : deck [] r=Ballot.stream [] r := by
    rw [deck,Ballot.stream,List.length_nil,Nat.log2_zero];rfl
  rw [row,g];rfl

def Receives (P u : Word) :=
  ∃k v,(machine P).state (false,u) k=(false,v) ∧ detector.eventually (row v (cell a))

theorem transfer (P u : Word) : Receives a P u ↔ Ballot.Receives a P u := by
  unfold Receives Ballot.Receives Ballot.launch
  simp only [equivalent]

theorem contacts (y : (machine P).state (false,u) k=(false,v))
    (e : v.length%2^(h+1)=2^h) (g : (machine P).state (false,v) (h+1)=(true,w))
    (b : w[r]?=some true) :
    let z := port v r h
    let j := k+(h+1)
    Stores z w (rest v r h) ∧ (∀i<w.length,
      valid z i=true ∧ Fires P u (command P u j i) (data z i) ∧
      ∀n,watch P u (command P u j i) n (DoubleRelay.Bobbin.Weave.QueueRun.seed (machine P) u)=
        (!(data z i))) ∧ valid z w.length=false ∧ ¬detector.eventually (row v r) := by
  have f := receive e g b
  have s := f.returns rfl
  refine ⟨s,?_,s.endOf.1,fun x=>Bool.noConfusion (f.alarm.correct.mp x)⟩
  intro i l
  have a := s.read (List.getElem?_eq_getElem l)
  rw [a.2.1]
  have d := phase (advance y g) (List.getElem?_eq_getElem l)
  exact ⟨a.1,d,reading d⟩

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem fixed :
    Receives Coupler.Beacon.board Twin.Fixed.P (Coupler.Beacon.raw p s) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (transfer _ _ _).trans (Ballot.fixed p s)

theorem entire (d : ¬Halts (Two.step p) (Two.stopped p) s)
    (y : (machine Twin.Fixed.P).state (false,Coupler.Beacon.raw p s) k=(false,v)) (l : 0<v.length) :
    let r := cell Coupler.Beacon.board
    let P := Twin.Fixed.P
    let u := Coupler.Beacon.raw p s
    ∃h w,(machine P).state (false,u) (k+(h+1))=(true,w) ∧
      (let z := port v r h
       Stores z w (rest v r h) ∧ (∀i<w.length,
         valid z i=true ∧ Fires P u (command P u (k+(h+1)) i) (data z i) ∧
         ∀n,watch P u (command P u (k+(h+1)) i) n (Twin.Fixed.row p s)=(!(data z i))) ∧
       valid z w.length=false ∧ ¬detector.eventually (row v r)) := by
  obtain ⟨h,e⟩ := Ballot.existsRank l
  obtain ⟨w,g,_⟩ := Ballot.sweep Twin.Fixed.P e
  have b := advance y g
  obtain ⟨f,z⟩ := Twin.compact_correct Universal.program (Universal.initial p s)
  have r := Coupler.Beacon.board.represents (Twin.controller Universal.program)
    (Twin.present (Universal.initial p s))
  have t := mt (z.trans (Universal.fixed p s)).mp d
  have q := highOnly _ _ (Twin.nonempty Universal.program) r f t _ b
  exact ⟨h,w,b,contacts y e g q⟩

end Rule30.MovingReel.Recast
