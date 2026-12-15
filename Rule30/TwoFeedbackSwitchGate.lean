import Rule30.TwoFeedbackBranchTrace

/-!
Site 77 is the current label bit and site 80 indicates Y zero. In
this interpretation the two signals exchange roles after one slot.
An isolated change to either of two later raw samples reverses both
returned signals, with all remaining commands intact.
-/
namespace Rule30.Two.Feedback.Control.Switch
open Recurrent Recurrent.Line Packet Plan.Packed Routing Routing.Op Stride

def positive (l : Level) := low l ^^ high l
def bits (y b : Bool) := pair (y ^^ b) b

theorem reads (y b : Bool) : positive (bits y b)=y ∧ high (bits y b)=b := by decide +revert
theorem unpack (l : Level) : bits (positive l) (high l)=l := by decide +revert

def tick (pc : Bool) : Nat := if pc then 11 else 37
def site (pc : Bool) : Int := if pc then 69 else 57
def change (r : Row) (pc : Bool) := toggle (run r (tick pc)) (site pc)
def resume (r : Row) (pc : Bool) : Row := fun i => run (change r pc) (546-tick pc) (i-252)

private def initial (l : Level) := join 1 57 (prior 3) (word (phase l))
private def index (pc : Bool) : Nat := if pc then 115 else 77
private def marked (l : Level) (pc : Bool) :=
  evolve (initial l) (tick pc) ^^^ (1 <<< index pc)

private def startSize (l : Level) (pc : Bool) := [106,142,109,144,108,146,106,143][2*l.val+pc.toNat]!
private def endSize (l : Level) (pc : Bool) := [102,102,105,103,104,106,102,105][2*l.val+pc.toNat]!
private def first (l : Level) (pc : Bool) := Stride.parse [
  "3333331333333",
  "31313",
  "3333331333333",
  "11333",
  "3333333133333",
  "13331",
  "3333133333333",
  "11333"][2*l.val+pc.toNat]!
private def middle (l : Level) (pc : Bool) := Stride.parse [
  "11",
  "133133333113",
  "11",
  "3333133333",
  "11",
  "1333333333",
  "11",
  "3333333331"][2*l.val+pc.toNat]!
private def last (l : Level) (pc : Bool) := Stride.parse [
  "13331333333333333333133331133333333333313333333333333333331333333333333333133333333333333333133333333333311333333333333333333331331333313313333333333333333333333333333333333333333",
  "133333333333133331313333333333333313333333333333333333333333333333333331133333333133313333333333333333333333333333331333333333333333333333333333333313133333333333333333333333333",
  "11333333333333333333333333313333333333333333333131333333331313333333333333333333313313333133133333333333333333333333313333333333133333333333333333333333313333333333133333333333333",
  "33333333331333311333333333333133333333333333333313333333333333331333333333333333331333333333333113333333333333333333313313333133133333333333333333333333313333333333133333333333333",
  "1333333331333333333333333333333333333333333133333333333133333333333333333331333333333333333333333311333333333333333331333333333333333333333333333333333333333333331333333333333",
  "333333333333333331333333333333333333313133333333131333333333333333333331331333313313333333333333333333333331333333333313333333333333333333333333333333333333333333331333333333333",
  "13113333333333333333331333313133333333333333133333333333333333333333333333333333311333333331333133333333333333333333333333333313333333333333333333333333333333131333333333333313333",
  "3333333333333333333333333333333331333333333331333333333333333333313333333333333333333333113333333333333333313333333333333333333333313333333333133333333333333333333333313333333"][2*l.val+pc.toNat]!

private theorem initial_ok (l : Level) (pc : Bool) :
    elapsed (first l pc)=tick pc ∧
    checkSteps (evolve (initial l) (tick pc)) (startSize l pc) 159 (initial l) (first l pc)=true ∧
    index pc<startSize l pc ∧
    (evolve (initial l) (tick pc)).testBit (index pc)=(!(if pc then high l else positive l)) := by
  decide +revert +kernel

private theorem middle_ok (l : Level) (pc : Bool) :
    elapsed (middle l pc)=39-tick pc ∧
    checkSteps (evolve (marked l pc) (39-tick pc)) (endSize l pc) (startSize l pc)
      (marked l pc) (middle l pc)=true := by decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem end_ok (l : Level) (pc : Bool) :
    prepared 39 (endSize l pc) (evolve (marked l pc) (39-tick pc)) (phase (l+3))
      (last l pc)=true := by decide +revert +kernel

variable {r y : Row} {w : Word} {l : Level}

theorem sensors (a : Holds r w y l) : r 77=high l ∧ r 80=(!positive l) := by
  have f : ∀ l, (word (phase l)).testBit 80=(!positive l) := by decide +kernel
  exact ⟨a.read.2.1,(a.data 80 (by decide)).symm.trans (f l)⟩

private theorem start_data (a : Holds r (0::w) y l) :
    Has r (-57) 159 (initial l) := by
  have h : LeftEq r (Line.clock 3 (Line.clock 39 (load w y))) := a.base
  have g : Has r (-57) 57 (prior 3) := by
    intro i hi
    rw [(Recurrent.before (x:=ground) (fun _ _ => rfl) 3 (by decide)) i hi,h _ (by omega),
      command_word 3 (Line.clock 39 (load w y)) _ (by omega) (by omega)]
    rfl
  exact g.append a.data

private theorem sample_data (a : Holds r (0::w) y l) (pc : Bool) :
    Has (run r (tick pc)) (-57+↑(tick pc)) (startSize l pc) (evolve (initial l) (tick pc)) := by
  have g := sound (start_data a) (initial_ok l pc).2.1
  rwa [(initial_ok l pc).1] at g

theorem sample (a : Holds r (0::w) y l) (pc : Bool) :
    run r (tick pc) (site pc)=(!(if pc then high l else positive l)) := by
  have g := (sample_data a pc (index pc) (initial_ok l pc).2.2.1).symm
  rw [show -57+↑(tick pc)+↑(index pc)=site pc by cases pc <;> decide] at g
  exact g.trans (initial_ok l pc).2.2.2

private def turn3 (r : Row) (pc : Bool) : Row := fun i => run (change r pc) (39-tick pc) (i-18)

private theorem left (a : Holds r (0::w) y l) (pc : Bool) :
    LeftEq (turn3 r pc) (Line.clock 39 (load w y)) := by
  intro i hi
  have h : LeftEq r (Line.clock 3 (Line.clock 39 (load w y))) := a.base
  have u := clock_read h i hi
  change run r 39 (i-18)=_ at u
  rw [← u,show (39:Nat)=tick pc+(39-tick pc) by cases pc <;> decide,run_add,turn3]
  apply light_cone
  intro j _ hj
  exact if_neg (show j≠site pc by unfold site;split <;> omega)

private theorem middle_data (a : Holds r (0::w) y l) (pc : Bool) :
    Has (turn3 r pc) 0 (endSize l pc) (evolve (marked l pc) (39-tick pc)) := by
  have h : Has (change r pc) (-57+↑(tick pc)) (startSize l pc) (marked l pc) := by
    cases pc <;> exact changed (sample_data a _) _
  have p := sound h (middle_ok l pc).2
  intro i hi
  rw [p i hi,turn3,(middle_ok l pc).1]
  congr 1
  unfold tick
  split <;> omega

theorem feedback (a : Holds r (0::w) y l) (pc : Bool) :
    Holds (resume r pc) w y (l+3) := by
  have p := load_segment (left a pc) (middle_data a pc) (by decide) (end_ok l pc)
  have g : frame (turn3 r pc) 39=resume r pc := by
    funext i
    unfold frame turn3 resume
    rw [translate,← run_add]
    have t : tick pc≤37 := by cases pc <;> decide
    congr 1 <;> omega
  rwa [g] at p

/-- For the normal run, the incoming positive Y bit becomes the
label bit and the incoming label bit becomes the zero bit.
Changing either sample makes both returned bits complementary. -/
theorem exchange (a : Holds r (0::w) y l) (pc : Bool) :
    frame r 42 77=positive l ∧ frame r 42 80=high l ∧
    resume r pc 77=(!positive l) ∧ resume r pc 80=(!high l) := by
  obtain ⟨x,z⟩ := sensors a.next
  obtain ⟨b,c⟩ := sensors (feedback a pc)
  rw [x,z,b,c]
  have u : ∀ i, high (act 0 i)=positive i ∧ (!positive (act 0 i))=high i ∧
      high (i+3)=(!positive i) ∧ (!positive (i+3))=(!high i) := by decide
  exact u l

end Rule30.Two.Feedback.Control.Switch
