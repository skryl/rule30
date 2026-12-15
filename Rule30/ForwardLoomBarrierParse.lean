import Rule30.ForwardLoomBarrierVeto

/-! Check the contrast on actual moving Queue cells. -/
namespace Rule30.SparseTag.Posting
open ForwardLoom
open Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Focus.Path (state elapsed)
open Offset (raw)

variable (d m n : Nat) (b : Bool) {i : Nat}

def vetoRow (k : Nat) : Row := fun r =>
  veto d m n b k (r+↑(Record.stamp (raw (d+1) m n b) k))

theorem vetoTap (i : Nat) :
    let c := clock d m n b
    Rightmost (vetoRow d m n b i) (c.row (elapsed program (raw (d+1) m n b) i))
      (c.tap (3*i+1)) := by
  dsimp only
  have g (r : Int) :
      (clock d m n b).row (elapsed program (raw (d+1) m n b) i) r=
        launchRow d m n b i (r+↑(Record.stamp (raw (d+1) m n b) i)) := by
    rw [Clock.row,Ruler.frame,launchRow,(trace d m n b).time,(actual d m n b).1]
  constructor
  · rw [g]
    exact (vetoSingle ..).mpr rfl
  intro r l
  rw [g]
  apply Classical.byContradiction
  intro h
  have a := (vetoSingle ..).mp h
  unfold markSite at a
  apply (Int.ne_of_gt l)
  omega

theorem contrast (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i) :
    let c := clock d m n b
    let w := raw (d+1) m n b
    let z := elapsed program w i
    c.parse (c.row z) (3*i) (state program w i).tape=true ∧
    (∀ j v,c.parse (vetoRow d m n b i) j (true::v)=false) ∧
    detector.eventually (veto d m n b i) := by
  let c := clock d m n b
  let w := raw (d+1) m n b
  let z := elapsed program w i
  have l : Focus.Path.live program w (i+1) := by
    intro j u
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with g|rfl
    · exact (a j g).1
    exact (trace d m n b).steady _ a
  refine ⟨(moving d m n b i l).2.1,?_,vetoAlarm d m n b h a⟩
  have t : c.E+z=launch (3*i) (state program w i).tape := (Focus.Path.reaches a.live).2
  have q : (state program w i).tape.head?=some true := h.2
  cases e : (state program w i).tape with
  | nil => rw [e] at q;cases q
  | cons s v =>
    rw [e] at q
    rw [e,show s=true from Option.some.inj q] at t
    exact Clock.erased t (vetoTap d m n b i)

end Rule30.SparseTag.Posting
