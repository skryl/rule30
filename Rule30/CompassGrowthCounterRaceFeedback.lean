import Rule30.CompassGrowthCounterRaceCancelWake

/-!
A second independent amount reaches the stationary equality marker.
The incoming pair consists of one difference from the wall and a
literal zero. Neither input depends on a future counter comparison.
The inner ray sees an inverted right neighbor, so its update can
be integrated with a period-143 potential.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Queue.Flare (bit)
open Ruler (frame)

def visit (p i : Nat) := base p+138+11*i
def finish (p i : Nat) := visit p i+11
def ray (p y : Nat) : Int := 5-↑(visit p y)
def source (p y : Nat) :=
  Growth.replace (Growth.replace ether (ray p y) (!(ether (ray p y)))) (ray p y-1) false

def index (p y t : Nat) : Int := 11+ray p y+40*↑t
def charge (j : Int) :=
  (0x31cc82cd61ca2274238eb4cd8394346a377e:Nat).testBit (j%143).toNat

theorem same {i j : Int} (h : i%143=j%143) : charge i=charge j := by
  rw [charge,charge,h]

private theorem cycle (i : Fin 143) :
    localRule (charge i.val) (!bit (↑i.val+1)) (bit (↑i.val+2))=charge (↑i.val+40) := by
  decide +revert +kernel

theorem integrated (i : Int) :
    localRule (charge i) (!bit (i+1)) (bit (i+2))=charge (i+40) := by
  let k : Fin 143 := ⟨(i%143).toNat,by omega⟩
  have h : (k.val:Int)=i%143 := by unfold k;simp;omega
  rw [same (i:=i) (j:=k.val) (by omega),
    Queue.Flare.same (i:=i+1) (j:=↑k.val+1) (by omega),
    Queue.Flare.same (i:=i+2) (j:=↑k.val+2) (by omega),
    same (i:=i+40) (j:=↑k.val+40) (by omega)]
  exact cycle k

def phase (y : Nat) : Fin 13 := ⟨y%13,by omega⟩
def advance (r : Fin 13) : Fin 13 := ⟨(r.val+1)%13,by omega⟩
def send (r : Fin 13) := charge (21-11*↑r.val) ^^ charge 107

theorem next (i : Nat) : phase (i+1)=advance (phase i) := by
  apply Fin.ext
  dsimp [phase,advance]
  omega

variable (p y : Nat)

theorem higher (t : Nat) {j : Int} (l : ray p y+↑t<j) :
    run (source p y) t j=run ether t j := by
  apply light_cone
  intro i a _
  rw [source,Growth.replace,if_neg (by omega),Growth.replace,if_neg (by omega)]

theorem outer (t : Nat) :
    run (source p y) t (ray p y+↑t)= !(bit (index p y t+1)) := by
  have q : Rightmost (source p y) ether (ray p y) := by
    constructor
    · simp [source,Growth.replace,show ray p y≠ray p y-1 by omega]
    intro i h
    rw [source,Growth.replace,if_neg (by omega),Growth.replace,if_neg (by omega)]
  have f := (q.after t).1
  rw [periodic,show 12+39*↑t+(ray p y+↑t)=index p y t+1 by unfold index;omega] at f
  exact (by decide : ∀ a b : Bool,a≠b → a=(!b)) _ _ f

theorem inner (t : Nat) :
    run (source p y) t (ray p y-1+↑t)=(charge (index p y 0) ^^ charge (index p y t)) := by
  induction t with
  | zero => simp [run,source,Growth.replace]
  | succ t ih =>
    rw [run,step,show ray p y-1+↑(t+1:Nat)-1=ray p y-1+↑t by omega,
      show ray p y-1+↑(t+1:Nat)=ray p y+↑t by omega,ih,outer,higher _ _ _ (by omega),periodic,
      show 12+39*↑t+(ray p y+↑t+1)=index p y t+2 by unfold index;omega,
      show index p y (t+1)=index p y t+40 by unfold index;omega,←integrated]
    exact (by decide : ∀ a b c d : Bool,localRule (a ^^ b) c d=(a ^^ localRule b c d)) _ _ _ _

theorem startCharge : charge (index p y 0)=charge (21-11*↑(phase y).val) := by
  apply same
  unfold index ray visit base
  dsimp [phase]
  omega

theorem read : run (source p y) (visit p y) 4=send (phase y) := by
  have f := inner p y (visit p y)
  rw [show ray p y-1+↑(visit p y)=4 by unfold ray;omega,startCharge,
    same (i:=index p y (visit p y)) (j:=107) (by unfold index ray visit base;omega)] at f
  exact f

theorem output : run (source p y) (finish p y) 15= !(send (phase y)) := by
  have f := inner p y (finish p y)
  rw [show ray p y-1+↑(finish p y)=15 by unfold ray finish;omega,startCharge,
    same (i:=index p y (finish p y)) (j:=118) (by unfold index ray finish visit base;omega)] at f
  rw [f,send]
  cases charge (21-11*↑(phase y).val) <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
