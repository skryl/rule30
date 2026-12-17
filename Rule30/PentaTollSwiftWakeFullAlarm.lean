import Rule30.PentaTollSwiftWakeFull

/-!
Two fixed alarm patterns. Each uses a path with a one-cell periodic
offset from a west-moving ray. The clock controls only the location
of the observations. Every tick after the first row is tested.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
open Clock Carrier
set_option Elab.async false
set_option maxHeartbeats 2400000

def lane (j q t : Nat) := j + if t%8=q then 1 else 0
def path (j q t : Nat) : Int := ↑(lane j q t)-↑t

def carryAlarm (x : Row) (t : Nat) :=
  let f := path 9 6
  0<t ∧ run x t (f t)=false ∧ run x (t-1) (f (t-1))=true ∧
    run x (t-1) (f (t-1)-2)=false

def threeAlarm (x : Row) (t : Nat) :=
  let f := path 28 2
  0<t ∧ run x t (f t)=true ∧ run x (t-1) (f (t-1))=false ∧
    run x (t-1) (f (t-1)-1)=false ∧ run x (t-1) (f (t-1)-2)=false

def readings (r : Nat → Nat → Bool) (t : Nat) : Bool × Bool :=
  let j := lane 9 6 (t-1)
  let k := lane 28 2 (t-1)
  (decide (0<t) && !r t (lane 9 6 t) && r (t-1) j && !r (t-1) (j-2),
   decide (0<t) && r t (lane 28 2 t) && !r (t-1) k &&
     !r (t-1) (k-1) && !r (t-1) (k-2))

def expected (a b c : Bool) (t : Nat) : Bool × Bool :=
  ((decide (t=6) && (a ^^ b) && c) ||
     (decide (14≤t ∧ t%8=6) && carry a b c),
   decide (34≤t ∧ t%8=2) && a && b && c)

def scan (x : Row) := readings (fun t j => ray x t j)
def raw (a b c : Bool) (t j : Nat) := (iterate (start a b c) t).testBit j

theorem location (j q t : Nat) (d : Nat) (h : d≤j) (x : Row) :
    ray x t (↑(lane j q t-d:Nat))=run x t (path j q t-↑d) := by
  rw [ray,path,show (↑(lane j q t-d:Nat):Int)-↑t= ↑(lane j q t)-↑t-↑d by unfold lane;split <;> omega]

theorem operational (x : Row) (t : Nat) :
    (carryAlarm x t ↔ (scan x t).1=true) ∧
    (threeAlarm x t ↔ (scan x t).2=true) := by
  have h (j q t : Nat) : ray x t (↑(lane j q t))=run x t (path j q t) := rfl
  simp only [carryAlarm,threeAlarm,scan,readings,
    location 9 6 (t-1) 2 (by decide) x,location 28 2 (t-1) 1 (by decide) x,
    location 28 2 (t-1) 2 (by decide) x,h]
  simp [and_assoc]

theorem computed (a b c : Bool) (t : Nat) :
    scan (seed a b c) t=readings (raw a b c) t := by
  have e (u j : Nat) (h : j<30) : raw a b c u j=ray (seed a b c) u j :=
    exact a b c u j h
  dsimp only [scan,readings]
  rw [e _ (lane 9 6 t) (by unfold lane;split <;> omega),e _ (lane 9 6 (t-1)) (by unfold lane;split <;> omega),
    e _ (lane 9 6 (t-1)-2) (by unfold lane;split <;> omega),e _ (lane 28 2 t) (by unfold lane;split <;> omega),
    e _ (lane 28 2 (t-1)) (by unfold lane;split <;> omega),
    e _ (lane 28 2 (t-1)-1) (by unfold lane;split <;> omega),
    e _ (lane 28 2 (t-1)-2) (by unfold lane;split <;> omega)]

private theorem short :
    ∀ a b c : Bool,∀ i : Fin 42,readings (raw a b c) i=expected a b c i :=
  by decide +kernel

theorem prelude (a b c : Bool) (t : Nat) (l : t<42) :
    scan (seed a b c) t=expected a b c t :=
  (computed a b c t).trans (short a b c ⟨t,l⟩)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
