import Rule30.FlareInverterWest

/-! A finite chain of physical inversions moves a data bit one
cell west per tick. Its length controls the receiver phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter.Chain
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n d k : Nat}

def prepare (x : Row) (t : Nat) (i : Int) : Nat → Row
  | 0 => x
  | d+1 => Pin.install (prepare x t i d) (t+d) (i-↑d)

def place (t d : Nat) := Pin.place (t+d)+↑d
def shift (t : Nat) (i : Int) (d : Nat) := place t d-i
def due (t d : Nat) := Pin.due (t+d)
def plate (x : Row) (t : Nat) (i : Int) (d : Nat) :=
  Pin.connect (prepare x t i d) (t+d) (i-↑d)

def swap (b : Bool) : Nat → Bool
  | 0 => b
  | d+1 => !(swap b d)

theorem geometry (t d : Nat) (i : Int) :
    Pin.shift (t+d) (i-↑d)=shift t i d := by unfold shift place Pin.shift;omega

theorem upper (x : Row) (t : Nat) (i : Int) (d u : Nat) (j : Int) (l : i-↑t≤j-↑u) :
    run (prepare x t i d) u j=run x u j := by
  induction d with
  | zero => rfl
  | succ d ih => rw [prepare,Pin.rays _ _ _ _ _ (by omega),ih]

theorem stage (x : Row) (t : Nat) (i : Int) (d : Nat) :
    run (prepare x t i d) (t+d) (i-↑d)=swap (run x t i) d := by
  induction d with
  | zero => simp [prepare,swap]
  | succ d ih =>
    rw [prepare,←Nat.add_assoc,show i-↑(d+1:Nat)=i-↑d-1 by omega,
      Inverter.inverted,ih,swap]

theorem control (x : Row) (t : Nat) (i : Int) (e : k<d) :
    run (prepare x t i d) (t+k) (i-↑k-1)=false := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [prepare]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|l
    · exact (Inverter.pair ..).2
    rw [Pin.rays _ _ _ _ _ (by omega),ih l]

theorem original (x : Row) (t : Nat) (i : Int) (d u : Nat) (j : Int) (l : i-↑t≤j-↑u) :
    run (plate x t i d) u (j+shift t i d)=run x u j := by
  rw [plate,←geometry,Pin.original _ _ _ _ _ (by omega),upper _ _ _ _ _ _ l]

theorem contact (x : Row) (t : Nat) (i : Int) (d : Nat) :
    run (plate x t i d) t (place t d)=run x t i := by
  have g := original x t i d t i (by omega)
  rwa [show i+shift t i d=place t d by unfold shift;omega] at g

theorem gate (x : Row) (t : Nat) (i : Int) (e : k<d) :
    run (plate x t i d) (t+k) (place t d-↑k-1)=false := by
  rw [show place t d-↑k-1=i-↑k-1+shift t i d by unfold shift;omega,
    plate,←geometry,Pin.original _ _ _ _ _ (by omega)]
  exact control x t i e

theorem endBit (x : Row) (t : Nat) (i : Int) (d : Nat) :
    run (plate x t i d) (t+d) (Pin.place (t+d))=swap (run x t i) d := by
  rw [plate,Pin.reads,stage]

theorem detects (x : Row) (t : Nat) (i : Int) (d : Nat) :
    Column.detects (plate x t i d) ↔ swap (run x t i) d=true := by
  rw [plate,Pin.detects,stage]

theorem heard (x : Row) (t : Nat) (i : Int) (d u : Nat) :
    Column.Heartbeat.breaks (plate x t i d) u ↔ swap (run x t i) d=true ∧ due t d=u := by
  rw [plate,Pin.heard,stage,due]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter.Chain
