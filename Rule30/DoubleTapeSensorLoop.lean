import Rule30.DoubleTapeSensorGate

/-! The lower program replenishes itself, even when every new
upper word differs. The last 56 ticks of each round use the
sensor immediately after the fourteenth geometric return. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
open Ruler Routing.Op Two.Feedback.Five
open Loop (Reached)
set_option Elab.async false

def period : Nat := 91673
def rest (y : Row) := Guarded.compile (Guarded.delay 6681) (Beacon.route 14 (gate y))
def plan (y : Row) := Ring.body false (rest y)
def probe (x : Row) := shift (run x 91617) 22
def high (x : Row) := keep (probe x)

variable {x y : Row} {k n : Nat}

theorem plan.pins (p : Pins x k y) : Pins (plan x) (period+k) (plan y) := by
  have a := Guarded.compile.preserve (Guarded.delay 6681) (Beacon.route.pins 14 (gate.pins p))
  rw [Guarded.delay.cells] at a
  have b := Ring.body.pins false a
  rw [show Loop.width false=1 by rfl,
    show 2352+1+(2*6681+(5420*14+(78+k)))=period+k by unfold period;omega] at b
  exact b

def repeatPlan : Nat → Row
  | 0 => fun _ => false
  | n+1 => plan (repeatPlan n)

def material : Row := fun j => repeatPlan ((-j).toNat/period+1) j
def Ready (x : Row) := LeftEq x material ∧ x 1=true
def seed (q : Bool) (tail : Row) : Row :=
  fun i => if i<0 then material i else if i=0 then q else if i=1 then true else tail i

theorem commonPrefix {m : Nat} (a : k≤n) (b : k≤m) :
    Pins (repeatPlan n) (period*k) (repeatPlan m) := by
  induction k generalizing n m with
  | zero => intro i lo hi;omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [repeatPlan,repeatPlan,Nat.mul_succ,Nat.add_comm]
        exact plan.pins (ih (by omega) (by omega))

theorem fixed (n : Nat) : Pins material (period*n) (repeatPlan n) := by
  intro i lo hi
  have small : (-i).toNat≤period*((-i).toNat/period+1) := by unfold period;omega
  by_cases le : n≤(-i).toNat/period+1
  · exact commonPrefix le (Nat.le_refl n) i lo hi
  exact commonPrefix (Nat.le_refl _) (Nat.le_of_lt (Nat.lt_of_not_ge le)) i (by omega) hi

theorem supply : LeftEq material (plan material) := by
  intro i hi
  let n := (-i).toNat/period+1
  have lo : -↑(period*n:Nat)≤i := by unfold n period;omega
  have a := fixed (n+1) i (by rw [Nat.mul_succ];omega) hi
  rw [repeatPlan] at a
  exact a.trans (plan.pins (fixed n) _ (by omega) hi).symm

theorem seed.ready (q : Bool) (tail : Row) : Ready (seed q tail) :=
  ⟨fun _ hi => if_pos hi,by simp [seed]⟩

theorem Ready.input (h : Ready x) : LeftEq x (plan material) := h.1.trans supply

theorem probe.endTime (x : Row) : Guarded.after (probe x) 56 78=run x period := by
  rw [probe,Loop.moved,←run_add,show (22:Int)+↑(56:Nat)-↑(78:Nat)=0 by decide,
    show 91617+56=period by decide]
  funext i
  rw [shift,Int.add_zero]

theorem probe.beginTime (x : Row) : Guarded.after x 91617 91595=probe x := by
  funext i
  rw [Guarded.after,shift,frame,probe,shift,
    show i+ -↑(91595:Nat)+↑(91617:Nat)=i+22 by omega]

theorem Ready.opening (h : Ready x) :
    Ring.Gate x false ∧ Reached (probe x) (gate material) (x 0) := by
  obtain ⟨a,f,_⟩ := Ring.body.send h.input h.2
  obtain ⟨_,l,b,u⟩ := Guarded.go (Guarded.delay 6681) f.1 f.2.2
  rw [Guarded.delay.ticks,Guarded.delay.cells] at l b u
  rw [Guarded.delay.compute] at b
  have e := Beacon.route.go l u
  rw [b,f.2.1,Bool.xor_false,show Beacon.invert 14 (x 0)=x 0 by cases x 0 <;> decide,
    Beacon.time,Guarded.after_after,Guarded.after_after,
    show 1314+6681+5973*14=91617 by decide,show 2353+2*6681+5420*14=91595 by decide,
    probe.beginTime] at e
  exact ⟨a,e⟩

theorem Ready.next (h : Ready x) :
    Ready (run x period) ∧ run x period 0=(x 0 && high x) := by
  obtain ⟨_,l,b,g⟩ := h.opening
  have z := gate.go l g
  rw [b,probe.endTime] at z
  exact ⟨⟨z.1,z.2.2⟩,z.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
