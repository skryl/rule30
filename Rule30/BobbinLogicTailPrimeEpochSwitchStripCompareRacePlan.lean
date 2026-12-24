import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareRaceCode

/-! The A operand is a generated word. Starting its western part
zero or two ticks later aligns the input to a single phase class.
The shift uses only A. The two eastern gate bits are always 0,1. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race

def raw (a : Nat) := word (literal false) (age a)

def cut (a : Nat) := Loop.frame (raw a) (skip a) (-↑(skip a))

def header (x : Row) : Row := fun i => if i< -2 then x i else decide (i= -1)

def prepared (a : Nat) := header (cut a)

def armed (x : Row) := x (-2)=false ∧ x (-1)=true

theorem initialized (a : Nat) : armed (prepared a) := ⟨rfl,rfl⟩

private theorem restrict (x : Row) (t : Nat) : read (header x) t=read x t := by
  have h : Marker.slice (header x) (-3) 0=Marker.slice x (-3) 0 := by
    funext j
    rw [Marker.slice,Marker.slice,Rule30.run,Rule30.run,header,if_pos (by omega)]
  rw [read,read,Marker.physical,Marker.physical x,h]

theorem reduced (a t : Nat) : read (prepared a) t=read (raw a) (skip a+t) := by
  rw [prepared,restrict,cut]
  funext j
  rw [read,read,Marker.slice,Marker.slice,Loop.translated,
    show -↑(skip a)+((-3:Int)-↑t-↑j)= -3-↑(skip a+t:Nat)-↑j by omega]

theorem preparedFirst (a : Nat) : first (prepared a) (arrivalA a) := by
  have r : first (raw a) (time a) := arrival (localDepth (exactIndex (8*a)))
  have g (t : Nat) : changed (prepared a) t ↔ changed (raw a) (skip a+t) := by
    unfold changed gate
    rw [reduced]
    have e : (skip a+t)%2=t%2 := by unfold skip;omega
    simp only [idle,e]
  constructor
  · rw [g,show skip a+arrivalA a=time a by unfold arrivalA skip;omega]
    exact r.1
  intro t h
  rw [g]
  exact r.2 _ (by unfold arrivalA at h;omega)

private theorem outside (a t : Nat) (i : Int) (l : i< -10-2*↑(age a)-↑t) :
    Rule30.run (raw a) t i=false := by
  induction t generalizing i with
  | zero => exact (westEdge (literal false) (age a)).2 _ (by omega)
  | succ t ih =>
    rw [Rule30.run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem finite (a : Nat) (i : Int) (l : i< -10-2*↑(age a) ∨ -1<i) :
    prepared a i=false := by
  rw [prepared,header]
  by_cases h : i< -2
  · rw [if_pos h,cut,Loop.frame]
    exact outside _ _ _ (by omega)
  rw [if_neg h,decide_eq_false (by omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race
