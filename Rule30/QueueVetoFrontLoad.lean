import Rule30.QueueVetoFrontTiming

/-! The upper loading and an arbitrary lower transmitter can
be verified separately. The reference train runs inside the
ordinary orbit, from the chosen staging time onward. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)

variable (w : Word) (b : Bool)

def stage := Copper.stitch (train w b) (train w b) (crown w.length) (beginAt w b)
def Retains (x : Row) := ∀ i≥pin w b, x i=stage w b i

theorem upper : pin w b<crown w.length := by
  have a := west w b
  have e := (geometry w.length).2.2
  omega

theorem installed : frame (stage w b) (beginAt w b)=train w b := by
  funext i
  by_cases h : i<crown w.length
  · exact Copper.lower _ _ _ _ _ h
  rw [stage,Ruler.same (Copper.upper _ _ _ _) _ _ (by omega),moving _ _ _ _ (by omega)]

theorem rail {x : Row} (h : Retains w b x) (i : Int) (l : crown w.length≤i) :
    x i=train w b i :=
  (h i (Int.le_trans (Int.le_of_lt (upper w b)) l)).trans (Copper.upper _ _ _ _ _ l)

theorem loaded {x : Row} (h : Retains w b x) (t : Nat) (i : Int) (l : pin w b≤i) :
    frame x (beginAt w b+t) i=frame (train w b) t i := by
  rw [Ruler.same h _ _ l,Ruler.add,installed]

theorem active {x : Row} (h : Retains w b x) :
    frame x (activation w b) (pin w b)=bit w b := by
  rw [alternatives,base,Nat.add_assoc,loaded w b h _ _ (Int.le_refl _)]
  have lo := (release w b).1 _ (west w b)
  cases u : bit w b
  · simp only [Bool.false_eq_true,if_false,Nat.add_zero]
    exact lo
  let c := ref w b
  have g (t : Nat) : c.row t=frame (train w b) t := by
    rw [Clock.row,show c.P=1 from rfl,Nat.one_mul];rfl
  have z := c.stride (ready w.length) (rank w.length) 3
  rw [g,g,Nat.mul_comm _ 3,show 2^rank w.length=half w.length from rfl,
      show c.tap (rank w.length)=pin w b from rfl,←pulse,lo] at z
  exact z

theorem earlierPass {x : Row} (h : Retains w b x) (r : Int)
    (a : pin w b≤r) (l : r<0) :
    frame x (base w b+reach r) r=bit w b := by
  rw [base,Nat.add_assoc,loaded w b h _ r a,Ruler.add]
  exact carried w b r l

theorem delivered {x : Row} (h : Retains w b x) :
    frame x (date w b) (pin w b)=bit w b := by
  have l := earlierPass w b h _ (Int.le_refl _) (west w b)
  rw [base,Nat.add_assoc,loaded w b h _ _ (Int.le_refl _)] at l
  rw [date,Nat.add_right_comm,base,Nat.add_assoc _ (ready _),Nat.add_assoc,
    loaded w b h _ _ (Int.le_refl _)]
  let c := ref w b
  have g (t : Nat) : c.row t=frame (train w b) t := by
    rw [Clock.row,show c.P=1 from rfl,Nat.one_mul];rfl
  have z := c.periodic (ready w.length+delay w b) (rank w.length+1) 2
    (pin w b) (c.decrease _)
  rw [g,g,Nat.pow_succ,←half,show half w.length*2*2=4*half w.length by omega] at z
  exact z.trans l

end Rule30.QueueVeto.Frontier
