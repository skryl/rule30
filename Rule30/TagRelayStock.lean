import Rule30.TagRelayPermitExperiment
import Rule30.HiddenTileHollyToggleClock
import Rule30.HiddenTileHollySerialPulse

/-! Mixed finite 69537-tick commands with a common release
onto period-101 stock. A program and an arbitrary horizon determine
all cells west of the register, independently of its initial contents. -/
namespace Rule30.TagRelay.Stock
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass (bit stock)

/-- Additional station programs must preserve the whole input strip
of the next turn and the sensor outside the fixed heartbeat tick. -/
structure Extension where
  step : Map
  last : Row → Row
  returns : ∀{x y i},Packet x (Launch (arm 5752 (last y))) i → Packet (run x period) y (step i)
  same : ∀{x y z i j t},Packet x (Launch (arm 5752 (last y))) i →
    Packet z (Launch (arm 5752 (last y))) j → t<period → t≠1291 →
    run x t sensor=run z t sensor

inductive Card where
  | permit (a : Value)
  | toggle (o : Toggle.Op)
  | map (f : Map)
  | custom (e : Extension)

def Card.step : Card → Map
  | .permit a => Permit.next a
  | .toggle o => Toggle.next o
  | .map f => f
  | .custom e => e.step

def Card.last : Card → Row → Row
  | .permit a => Permit.last a
  | .toggle o => Toggle.last o
  | .map f => Home.tail f
  | .custom e => e.last

def Card.load (c : Card) (y : Row) := Launch (arm 5752 (c.last y))
def Round (x : Row) (i : Value) (c : Card) (y : Row) := Packet x (c.load y) i
abbrev Script := Nat → Card
def maps (p : Script) : Feed := fun k => (p k).step
def value (p : Script) (i : Value) := state (maps p) 0 i

private def chain (p : Script) (k : Nat) : Nat → Row
  | 0 => Launch low
  | m+1 => (p k).load (chain p (k+1) m)

def tape (p : Script) (n k : Nat) := chain p k (n-k)
def Ready (x : Row) (p : Script) (n k : Nat) (i : Value) := Packet x (tape p n k) i
def board (p : Script) (n : Nat) (i : Value) := pack (tape p n 0) i

variable {x y z : Row} {p : Script} {i j : Value} {c : Card} {n k t : Nat}

theorem Round.signal (h : Round x i c y) :
    Launched (start x) 5752 (label i) (c.last y) := by
  obtain ⟨f,g⟩ := launch (y:=arm 5752 (c.last y)) h
  exact ⟨by decide,f,g⟩

theorem Round.returns (h : Round x i c y) : Packet (run x period) y (c.step i) := by
  cases c with
  | permit a => exact Permit.Round.returns (a:=a) (y:=y) h
  | toggle o => exact Toggle.Round.returns (o:=o) (y:=y) h
  | map f => exact Home.returned (f:=f) (y:=y) h
  | custom e => exact e.returns h

theorem Round.same (h : Round x i c y) (g : Round z j c y) (l : t<period) (e : t≠1291) :
    run x t sensor=run z t sensor := by
  cases c with
  | permit a => exact Permit.Round.equal (a:=a) (y:=y) h g (Nat.le_of_lt l) e
  | toggle o => exact Toggle.Round.equal (o:=o) (y:=y) h g (Nat.le_of_lt l) e
  | map f => exact Cycle.equal (f:=f) (y:=y) h g (Nat.le_of_lt l) e
  | custom d => exact d.same h g l e

theorem Ready.round (h : Ready x p n k i) (l : k<n) :
    Round x i (p k) (tape p n (k+1)) := by
  rw [Ready,tape,show n-k=(n-(k+1))+1 by omega,chain] at h
  exact h

theorem Ready.advance (h : Ready x p n k i) (l : k<n) :
    Ready (run x period) p n (k+1) ((p k).step i) := (h.round l).returns

theorem Ready.end (h : Ready x p n n i) : Serial.Loaded x [] i := by
  rw [Ready,tape,Nat.sub_self,chain] at h
  exact h

theorem Ready.same (h : Ready x p n k i) (g : Ready z p n k j) (l : k≤n)
    (a : t<period ∨ k=n) (e : t≠1291) : run x t sensor=run z t sensor := by
  by_cases w : k<n
  · exact (h.round w).same (g.round w) (a.resolve_right (by omega)) e
  obtain rfl : k=n := by omega
  apply h.end.same g.end
  intro r f
  have d : r=0 := Nat.eq_zero_of_le_zero f
  rw [d]
  exact e

theorem initial (p : Script) (n : Nat) (i : Value) : Ready (board p n i) p n 0 i :=
  Holly.packed _ _

theorem value.step (p : Script) (i : Value) (k : Nat) :
    value p i (k+1)=(p k).step (value p i k) := by rw [value,state,Nat.zero_add];rfl

theorem Ready.atTurn (h : Ready x p n 0 i) (a : k≤n) :
    Ready (Home.orbit x k) p n k (value p i k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Home.orbit,Nat.mul_succ,run_add,value.step]
    exact (ih (by omega)).advance (by omega)

theorem Ready.release (h : Ready x p n 0 i) :
    Trigger (start (Home.orbit x n)) (label (value p i n)) :=
  (h.atTurn (Nat.le_refl _)).end.trigger

theorem Ready.final (h : Ready x p n 0 i) (j : Int) (l : j< -819) :
    run x (anchor n) j=stock 99 (j+790) := by
  have b := h.release.1 (j+790) (by omega)
  rwa [start,Home.orbit,Fir.view,←run_add,show (-790:Int)+(j+790)=j by omega,
    low,if_pos (by omega)] at b

theorem Ready.exterior (h : Ready x p n 0 i) (d : Nat) :
    x (Serial.left (anchor n)-1-↑d)=bit (-↑d) := Serial.outside h.final d

abbrev Book := List Bool → Script
def install (b : Book) (m : List Bool → Nat) (q : List Bool → Value) :=
  Serial.plate (fun w => Serial.left (anchor (m w))) (fun w => Serial.width (m w))
    (fun w => board (b w) (m w) (q w))

theorem size (b : Book) (m : List Bool → Nat) (q : List Bool → Value) (w : List Bool) :
    ((install b m q).data w).length≤10817+709278*(m w) := by
  rw [install,Serial.plate,List.length_ofFn]
  exact Serial.width.bound _

theorem actual (b : Book) (m : List Bool → Nat) (q : List Bool → Value)
    (w : List Bool) (a : Int) (l : a<11) :
    (install b m q).row w a=board (b w) (m w) (q w) a :=
  Serial.plate.read (fun z => Serial.left (anchor (m z))) (fun z => Serial.width (m z))
    (fun z => board (b z) (m z) (q z)) w rfl (initial (b w) (m w) (q w)).exterior a l

theorem loaded (b : Book) (m : List Bool → Nat) (q : List Bool → Value) (w : List Bool) :
    Ready ((install b m q).row w) (b w) (m w) 0 (q w) := by
  constructor
  · intro r l
    rw [actual _ _ _ _ _ (by omega)]
    exact (initial (b w) (m w) (q w)).base _ l
  intro r l
  have e : width (entry (q w))≤11 := (by decide : ∀v : Value,width (entry v)≤11) _
  rw [actual _ _ _ _ _ (by omega)]
  exact (initial (b w) (m w) (q w)).word r l

end Rule30.TagRelay.Stock
