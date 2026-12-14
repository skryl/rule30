import Rule30.RecurrentTwinTape
import Rule30.RecurrentCoupleBoard

/-!
Two schedules. The short schedule uses 52 turns per instruction.
A sparse one retains every previous record and its nonlinear reader.
At either speed the same law sends a result to the next pair.
-/
namespace Rule30.Recurrent.Twin
open Couple (Pair both quiet route)

def tick (s : Schedule) (i : Nat) := 13*(34+s.epoch i)+stage (route i)
def base (s : Schedule) (i : Nat) : Int := 19*(34+(s.epoch i:Int))
def zoom (s : Schedule) (z : Row) (i : Nat) : Row := fun j => z (j-base s i)
def board (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :=
  Ruler.frame (input s cs a b) (tick s i)
def record (s : Schedule) (z : Row) (i : Nat) := stored (zoom s z i) (route i)
def low (s : Schedule) (i : Nat) := -2-base s i
def high (s : Schedule) (i : Nat) := snd (route i)-base s i
def lamp (s : Schedule) (i : Nat) := report (route i)-base s i
def cell (s : Schedule) (i : Nat) := -23-base s i
def readout (s : Schedule) (z : Row) (i : Nat) :=
  Ruler.frame z (65-stage (route i)) (cell s i)

def decode (w : Bool) (p : Pair) := if w then !(p.1 ^^ p.2) else p.1

theorem decoded (w : Bool) (c : Pair) (g : Bool) :
    decode w (source w c g) = c.1 ∧ (source w c g).2 = g := by
  obtain ⟨a,b⟩ := c
  decide +revert +kernel

theorem actual (s : Schedule) (z : Row) (i : Nat) :
    record s z i = (z (low s i),z (high s i)) := rfl

theorem see (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :
    zoom s (board s cs a b i) i = Ruler.frame (launch s cs a b i) (stage (route i)) := by
  funext j
  unfold zoom board tick launch
  unfold Ruler.frame frame
  rw [translate,← run_add]
  congr 1
  unfold base
  omega

theorem alive (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :
    Live (zoom s (board s cs a b i) i) (after s cs i) (route i) := by
  rw [see,← ordinary]
  exact (active (running _ _ _ _ _)).view _ _

theorem contact (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :
    record s (board s cs a b i) i = source (route i) (digit cs i) (state cs a b i) := by
  rw [record,see]
  exact (active (running _ _ _ _ _)).normal _

theorem target (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :
    board s cs a b i (cell s i) = (digit cs i).2 := by
  change zoom s (board s cs a b i) i (-23) = _
  rw [see]
  exact (active (running _ _ _ _ _)).fresh _

theorem transfers (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :
    let z := board s cs a b i
    let f := readout s z i
    let t := board s cs a b (i+1)
    f = (z (cell s i) ^^ law (record s z i)) ∧
    record s t (i+1) = source (route (i+1)) (digit cs (i+1)) f ∧
    t (high s (i+1)) = f := by
  have r := (alive s cs a b i).read false
  change Ruler.frame (zoom s (board s cs a b i) i) _ (-23) =
    ((board s cs a b i (cell s i) ^^ law (record s (board s cs a b i) i)) ^^ false) at r
  unfold zoom at r
  rw [Line.translated_right,Bool.xor_false] at r
  dsimp only
  refine ⟨r,?_⟩
  have q : readout s (board s cs a b i) i = state cs a b (i+1) :=
    r.trans (by rw [target,contact,tag_correct,state])
  rw [q,contact]
  exact ⟨rfl,(congrArg Prod.snd (contact s cs a b (i+1))).trans (decoded _ _ _).2⟩

theorem program (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :
    let z := launch s cs a b i
    z (-2) = !(digit cs i).1 ∧
    Ruler.frame z 47 (-23) = (digit cs i).2 ∧
    Ruler.frame z 51 (-23) = (digit cs i).2 ∧
    stored (Ruler.frame z 47) false = ((digit cs i).1,state cs a b i) ∧
    stored (Ruler.frame z 51) true = revise ((digit cs i).1,state cs a b i) ∧
    Ruler.frame z 65 (-23) = state cs a b (i+1) := by
  have a0 := active (running s cs a b i)
  refine ⟨field _ _ _ _ a0,a0.fresh false,a0.fresh true,a0.normal false,a0.normal true,?_⟩
  have h := (a0.result false quiet false).1
  rw [unedited,sent,quiet_result,tag_correct,Bool.xor_false] at h
  exact h

theorem stage_eq (w : Bool) : stage w = Couple.stage w + 44 := by cases w <;> rfl

def delay (s : Schedule) (i : Nat) :=
  13*s.gap i+stage (route (i+1))-stage (route i)

theorem enough (s : Schedule) (i : Nat) : 65 ≤ delay s i := by
  have := lengths (route i)
  have := (s.good i).1
  unfold delay
  omega

theorem next_tick (s : Schedule) (i : Nat) :
    tick s (i+1) = tick s i + delay s i := by
  have := lengths (route i)
  have := (s.good i).1
  rw [tick,tick,s.add,delay]
  omega

theorem sparse_delay (i : Nat) : delay sparse i = Couple.delay i := by
  rw [delay,stage_eq,stage_eq,Couple.route,Couple.arrival_time]
  change 13*Couple.sparse.gap i+_ - _ = _
  omega

theorem blank (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :
    Line.Blank (board s cs a b i) :=
  Line.Blank.future (x:=input s cs a b) (fun _ hi => right_tail _ _ _ _ _ (by omega)) _

end Rule30.Recurrent.Twin
