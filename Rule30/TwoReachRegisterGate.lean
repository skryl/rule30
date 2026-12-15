import Rule30.TwoReachRegisterLibrary

/-!
Any two four-state maps may share a slot. A conditional five-cycle
chooses the map at runtime. The first three calls have inverted
polarity. All intervening fixed maps, including that inversion,
are fused into seven physical layers.
-/
namespace Rule30.Two.Reach.Register
open Feedback.Five (State Device)
open Barrington (Cycle)

abbrev Table := Bool → Map

def Controls (d : Device) (e : Bool) := ∀ s, d.action s=Cycle.a.effect e s

private def minus (s : State) := (0:State)-s
private def after (s : State) := (1:State)-s

private theorem invert (s : State) (e : Bool) :
    after (Cycle.a.effect e (minus s))=Cycle.a.effect (!e) s := by
  decide +revert +kernel

private def pair (g : Device) (u : State → State) (d : Device) :=
  (Device.map u).seq (g.seq d)

def circuit (g : Device) (f : Table) : Device :=
  let u := layer (index (f false))
  let v := layer (index (f true))
  pair g (minus ∘ u 0) <|
  pair g (minus ∘ u 1 ∘ after) <|
  pair g (minus ∘ u 2 ∘ after) <|
  pair g (v 0 ∘ u 3 ∘ after) <|
  pair g (v 1) <|
  pair g (v 2) <|
  Device.map (v 3)

theorem cost (g : Device) (f : Table) : (circuit g f).cost=70+6*g.cost := by
  simp only [circuit,pair,Device.cost_seq,Device.cost_map]
  omega

theorem branch {g : Device} {e : Bool} (h : Controls g e) (f : Table) (s : Reg) :
    (circuit g f).action (encode s)=encode (f e s) := by
  unfold Controls at h
  let a := index (f false)
  let b := index (f true)
  have eq : (circuit g f).action (encode s)=leg b e (leg a (!e) (encode s)) := by
    simp only [circuit,pair,Device.apply_seq,Device.apply_map,Function.comp_apply,h,invert]
    rfl
  rw [eq]
  unfold a b
  rw [correct,correct]
  cases e <;> rfl

structure Test where
  device : Device
  bit : Bool
  controls : Controls device bit

def Test.race {d f : Race.Shape} (x : Race.Job d) (y : Race.Job f) (h : Nat) : Test :=
  ⟨Race.Station.source x y Race.equality h,Race.tied x y h,
    fun s => (Race.Station.action _ _ _ _ _).trans (Race.same_time x y s h)⟩

def Test.halt {d : Race.Shape} (x : Race.Job d) (h : Nat) : Test :=
  ⟨Race.Station.load ((d.script h .a).map (Barrington.read x.read)),x.hit h,
    fun s => ((Race.Station.loaded _).2 s).trans (x.act h .a s)⟩

structure Instruction where
  test : Test
  next : Table

/-- Spend two turns exposing the actual low bit, then invert the
rotation. This also repairs edited low bits of register levels 0, 1. -/
def marker := Device.key 1
def recover (s : State) : State := s+3

theorem marker_cost : marker.cost=2 := rfl

theorem recovered (s : State) : recover (marker.action s)=s := by
  decide +revert +kernel

def Instruction.core (v : Instruction) :=
  (Device.map recover).seq (circuit v.test.device v.next)

def Instruction.device (v : Instruction) := marker.seq v.core
def Instruction.step (v : Instruction) := v.next v.test.bit
def Instruction.length (v : Instruction) := 82+6*v.test.device.cost

theorem Instruction.cost (v : Instruction) : v.device.cost=v.length := by
  rw [device,Device.cost_seq,marker_cost,core,Device.cost_seq,Device.cost_map,Register.cost]
  unfold length
  omega

theorem Instruction.act (v : Instruction) (s : Reg) :
    v.device.action (encode s)=encode (v.step s) := by
  rw [device,Device.apply_seq,core,Device.apply_seq,Device.apply_map,recovered]
  exact branch v.test.controls v.next s

end Rule30.Two.Reach.Register
