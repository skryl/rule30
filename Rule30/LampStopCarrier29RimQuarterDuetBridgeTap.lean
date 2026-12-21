import Rule30.LampStopCarrier29RimQuarterDuetBridgeBank

/-! A second arithmetic register in the first two rays of the receiver.
Every second round the old countdown chooses complement or increment.
This schedule continues while other banks are running. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Tap

abbrev Digit := Bool × Bool
def number (p : Digit) := p.1.toNat+2*p.2.toNat
def atRay (x : Row) (n : Nat) : Digit := (x (-↑n),x (-↑(n+1:Nat)))
def tick (p : Digit) (q : Carry) : Digit :=
  (p.1 ^^ q.opened,p.2 ^^ (p.1 || q.bit))
def effect (p : Digit) (v : Trace) := v.foldl tick p

variable {x : Row} {n j r : Nat} {b d : Bool} {v : Trace}

theorem step (x : Row) (n : Nat) :
    atRay (frame x 1) n=tick (atRay x n) (trit x n 0) := by
  rw [atRay,atRay,Three.drift x 0,Three.drift x 0,
    Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
    show -↑n+1=(1-↑n:Int) by omega,show -↑n+2=(2-↑n:Int) by omega,
    show -↑(n+1:Nat)+1=(-↑n:Int) by omega,show -↑(n+1:Nat)+2=(1-↑n:Int) by omega]
  cases x (1-↑n) <;> cases x (2-↑n) <;> rfl

theorem run (h : Shows x n v) :
    atRay (frame x v.length) n=effect (atRay x n) v := by
  induction v generalizing x with
  | nil => rw [List.length_nil,Ruler.origin];rfl
  | cons q v ih =>
    have a : Shows (frame x 1) n v := by
      intro i l
      have z := h (i+1) (by simp;omega)
      rw [List.getElem_cons_succ] at z
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm]
      exact z
    rw [List.length_cons,Nat.add_comm,Ruler.add,ih a,step,h _ (by simp)]
    rfl

def pulse (live : Bool) (p : Nat) := if live then 3-p else (p+1)%4
def rest (x : Row) (n : Nat) := number (atRay x (n+11))
def atEight (x : Row) (n : Nat) := rest (frame x 8) n

theorem execute (l : x (-↑(n+9:Nat))=true) :
    rest (frame x 1) n=pulse (x (-↑(n+10:Nat))) (rest x n) := by
  rw [rest,step,Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
    show 2-↑(n+11:Nat)=(-↑(n+9:Nat):Int) by omega,
    show 1-↑(n+11:Nat)=(-↑(n+10:Nat):Int) by omega,l,rest]
  generalize x (-↑(n+10:Nat))=z
  generalize atRay x (n+11)=p
  rcases p with ⟨a,c⟩
  revert z a c
  decide +kernel

def Working (x : Row) (n r : Nat) (b : Bool) :=
  Cue x n r b true (Sensor.state false)

theorem front (a : Working x n r b) :
    Shows x n (incoming (decide (0<r))) := by
  cases r with
  | zero =>
    have f := a.fresh
    rw [Nat.mul_zero,Ruler.origin] at f
    cases b <;> exact f
  | succ r =>
    rw [decide_eq_true (by omega : 0<r+1)]
    change Shows x n Threshold.untouched
    intro i l
    have p : i<116 := by simpa [Threshold.untouched] using l
    have z := a.pause i (by simp [periods];omega)
    simp only [Threshold.untouched,periods,List.getElem_map,List.getElem_range] at z ⊢
    exact z

theorem bits (a : Working x n r b) (edit : Bool) :
    let z := change (frame x 8) n edit
    z (-↑(n+9:Nat))=true ∧ z (-↑(n+10:Nat))=(decide (0<r) ^^ edit) := by
  have h := front a
  have m : 8≤(incoming (decide (0<r))).length := by
    generalize decide (0<r)=k
    cases k <;> decide
  have z := current (Data.until a.data h m) edit
  have g : ∀k e, (altered (entry k) e).testBit 9=true := by decide +kernel
  exact ⟨(z 9 (by decide)).trans (g _ _),(z 10 (by decide)).trans (atContact _ _)⟩

theorem rotate (a : Working x n r b) (edit : Bool) :
    let z := change (frame x 8) n edit
    rest (frame z 1) n=pulse (decide (0<r) ^^ edit) (atEight x n) := by
  have e : rest (change (frame x 8) n edit) n=atEight x n := by
    cases edit
    · rfl
    unfold atEight rest atRay
    rw [change,if_pos rfl,if_neg (by omega),if_neg (by omega)]
  dsimp only
  rw [execute (bits a edit).1,(bits a edit).2,e]

theorem ahead (a : Working x n r b) (h : 2*j≤r) :
    Working (frame x (464*(2*j))) n (r-2*j) b := by
  have g := Cue.wait a h
  rwa [rounds,if_pos (by omega)] at g

def warmup := Sensor.common false
def rounds2 := send (word 136 (Sensor.state false)) (periods 2)

/-- The 928-tick idle stream subtracts one modulo four when observed at age eight. -/
theorem dec (p : Digit) :
    number (effect (effect p rounds2) warmup)=(number (effect p warmup)+3)%4 := by
  rcases p with ⟨a,c⟩
  revert a c
  decide +kernel

theorem warm (a : Working x n r b) :
    atEight x n=number (effect (atRay x (n+11)) warmup) := by
  have f := Sensor.reads (q:=false) (by intro h;contradiction) a.data (front a)
  exact congrArg number (run f.1)

theorem next (a : Working x n r b) (h : 2≤r) :
    atEight (frame x 928) n=(atEight x n+3)%4 := by
  have u := ahead (j:=1) a h
  have v : Shows x n (periods 2) := by
    intro i l
    have z := a.pause i (by simp [periods] at l ⊢;omega)
    simp only [periods,List.getElem_map,List.getElem_range] at z ⊢
    exact z
  have w := run (traffic a.data v)
  rw [length_send,show (periods 2).length=928 by simp [periods]] at w
  rw [warm u,w,warm a]
  exact dec _

theorem periodic (a : Working x n r b) (h : 2*j≤r) :
    atEight (frame x (464*(2*j))) n=(atEight x n+3*j)%4 := by
  induction j with
  | zero =>
    have u : atEight x n<4 := by
      unfold atEight rest number
      cases (atRay (frame x 8) (n+11)).1 <;>
        cases (atRay (frame x 8) (n+11)).2 <;> decide
    rw [Nat.mul_zero,Ruler.origin,Nat.add_zero,Nat.mod_eq_of_lt u]
  | succ j ih =>
    rw [show 464*(2*(j+1))=464*(2*j)+928 by omega,Ruler.add,
      next (ahead a (by omega)) (by omega),ih (by omega)]
    omega

end Tap
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
