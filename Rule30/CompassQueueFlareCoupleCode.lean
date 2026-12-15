import Rule30.CompassQueueFlareCoupleClock

/-! Uniform encoding for an arbitrary cyclic program, independent
switch commands and a register. The full initial tape can be tested
on an upper interval using the program's fixed reference clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple
open Pulse (Word)
open CTS (Program)
open Fast (Clock raw precision)
open Focus.Path (seed)
open ForwardLoom.Switch (Tape)
open ForwardLoom.Switch.Couple (incoming displacement stage)

abbrev Register := ForwardLoom.Switch.State

variable (p : Program) (w : Tape) (b : Register) (v : Word)

def source := Focus.age (seed p) (launch 0 v)
def depth := precision 0 v
def lift := displacement w (seed p) (depth v)
def upper := incoming w (source p v) (depth v)
def board := stage w b (upper p w v)
def start := ForwardLoom.Switch.origin w.length
def size := (↑(raw p).length+2-lift p w v-start w).toNat

def clock := ForwardLoom.Switch.Couple.clock w b (source p v) (depth v) (Focus.power (raw p))

theorem frozen : displacement w (source p v) (depth v)=lift p w v := by
  rw [displacement,source,Focus.location]
  rfl

theorem high (t : Nat) (i : Int) (l : ForwardLoom.Switch.Couple.cut w≤i) :
    Ruler.frame (board p w b v) t i=
      Ruler.frame (source p v).x t (i+lift p w v) := by
  rw [←frozen]
  exact ForwardLoom.Switch.Couple.kept w b (source p v) (depth v) t i l

theorem kept (t : Nat) (i : Int) (l : ForwardLoom.Switch.Couple.cut w≤i) :
    (clock p w b v).row t i=(seed p).row (launch 0 v+t) (i+lift p w v) := by
  rw [←Focus.aged,←frozen]
  exact ForwardLoom.Switch.Couple.rows w b (source p v) (depth v) (Focus.power (raw p)) _ _ l

theorem pins (j : Nat) (l : j≤depth v) :
    (clock p w b v).tap j=(seed p).tap j-lift p w v := by
  rw [clock,ForwardLoom.Switch.Couple.taps _ _ _ _ _ j l,frozen,source,Focus.location]

theorem loaded : (clock p w b v).Loaded p :=
  (ForwardLoom.Switch.Couple.table w b (source p v) (depth v) (Focus.power (raw p)) _).trans
    (Focus.agedLoaded _ _ (Focus.literal p))

theorem blank (i : Int) (l : start w+↑(size p w v)≤i) : board p w b v i=false := by
  have s : (seed p).tap (depth v)≤(seed p).d := by unfold Clock.tap;omega
  have g : (seed p).d≤↑(raw p).length+2 := (Focus.room _).1
  unfold size at l
  have a : ForwardLoom.Switch.Couple.cut w≤i := by unfold lift displacement at l;omega
  rw [board,ForwardLoom.Switch.Couple.higher _ _ _ _ a,upper,incoming,frozen]
  exact Focus.blank (seed p) _ (Focus.room _) _ _ (by omega)

def code (ops : Word → Tape) (init : Word → Register) : Encoding where
  left := (ForwardLoom.Switch.code ops init).left
  right := Watched.code.right
  start a := start (ops a)
  data a := List.ofFn fun i : Fin (size p (ops a) a) =>
    board p (ops a) (init a) a (start (ops a)+↑i.val)

theorem encoded (ops : Word → Tape) (init : Word → Register) :
    (code p ops init).row v=board p (ops v) (init v) v := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [board,ForwardLoom.Switch.Couple.plate _ _ _ _ h]
    simp only [ForwardLoom.Switch.code,Period.read,List.get_eq_getElem,
      List.getElem_ofFn,List.length_ofFn]
    apply Flare.same
    unfold start at *
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show start (ops v)+↑(i-start (ops v)).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ _ _ (by omega)]
  simp [Watched.code,Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple
