import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerTape

/-! Repeated physical instructions with a common layout.
A record acts on the current marker and charges for the newly
written bit. Short and table-compatible versions are provided. -/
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
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

open Rearm (West)

structure Form where
  ops : Bool → List Op
  width : Nat
  base : Nat
  delta : Nat
  pos : 0<width
  shape : ∀ b, rays (ops b)=width
  phase : ∀ b, phases (ops b)%29=0
  output : ∀ a b, eval (ops b) a=Logic.output a b
  time : ∀ a b, ticks (ops b)+29*cost (ops b) a=base+delta*(Logic.output a b).toNat

def small : Form where
  ops b := [.write b,.write true,.write true,.charge,.charge]
  width := 3251
  base := 2407
  delta := 58
  pos := by decide
  shape := by decide +kernel
  phase := by decide +kernel
  output := by decide +kernel
  time := by decide +kernel

/-- 163 charges on the result and 13 on its complement.
The final complement restores the result for the next record. -/
def large : Form where
  ops b := [.write b] ++ List.replicate 163 .charge ++
    [.write true] ++ List.replicate 13 .charge ++ [.write true]
  width := 86945
  base := 62640
  delta := 4350
  pos := by decide
  shape := by decide +kernel
  phase := by decide +kernel
  output := by decide +kernel
  time := by decide +kernel

def bit (v : RingScan.Tape) (a : Bool) : Nat → Bool
  | 0 => a
  | j+1 => Logic.output (bit v a j) (v j)

def total (v : RingScan.Tape) (a : Bool) : Nat → Nat
  | 0 => 0
  | j+1 => total v a j+(bit v a (j+1)).toNat

theorem budget (v : RingScan.Tape) (a : Bool) (j : Nat) : total v a j≤j := by
  induction j with
  | zero => exact Nat.le_refl 0
  | succ j ih => rw [total];cases bit v a (j+1) <;> simp <;> omega

def Form.delay (g : Form) (v : RingScan.Tape) (a : Bool) (j : Nat) :=
  g.base*j+g.delta*total v a j

def Form.stock (g : Form) (v : RingScan.Tape) : RingScan.Tape := fun i =>
  wire (g.ops (v (i/g.width))) 9 (fun _ => false) (i%g.width)

def Form.lane (g : Form) (v : RingScan.Tape) (j : Nat) (s : RingScan.Tape) :=
  Rec.concat (g.stock v) (g.width*j) s

variable {x : Row} {s v : RingScan.Tape} {n i j t : Nat} {a : Bool} {g : Form}

theorem Form.initial (h : West x n=g.lane v j s) (l : i≤j) :
    ∃r,West x n=g.lane v i r := by
  refine ⟨drop (West x n) (g.width*i),?_⟩
  have u := Nat.mul_le_mul_left g.width l
  funext k
  rw [Form.lane,Rec.concat]
  split
  · rw [h,Form.lane,Rec.concat,if_pos (by omega)]
  · simp only [drop];congr 1;omega

theorem Form.remainder (h : West x n=g.lane v j s) :
    West x (n+g.width*j)=s := by
  rw [show West x (n+g.width*j)=drop (West x n) (g.width*j) by
    funext i;simp [West,drop,Nat.add_assoc],h,Form.lane,Rec.tail]

theorem Form.next (h : West x n=g.lane v (j+1) s) :
    West x (n+g.width*j)=wire (g.ops (v j)) 9 s := by
  funext k
  rw [show West x (n+g.width*j) k=West x n (g.width*j+k) by
    simp only [West,drop,Nat.add_assoc],h,Form.lane,Nat.mul_succ,Rec.concat]
  by_cases d : k<g.width
  · rw [if_pos (by omega),Form.stock,
      Nat.mul_add_div g.pos,Nat.div_eq_of_lt d,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt d]
    exact headBits (by rw [g.shape];exact d)
  · rw [if_neg (by omega),tailBits (by rw [g.shape];omega),g.shape]
    congr 1;omega

theorem runLane (l : 2≤n) (f : Pair.Signal x n 9 t (some a)) (h : West x n=g.lane v j s) :
    Pair.Signal x (n+g.width*j) 9 (t+g.delay v a j) (some (bit v a j)) := by
  induction j generalizing s with
  | zero => simpa [Form.delay,total,bit]
  | succ j ih =>
    obtain ⟨r,y⟩ := Form.initial h (Nat.le_succ j)
    have w := (neutral (by omega) (ih y) (Form.next h) (g.phase _)).1
    rw [g.shape,Nat.add_assoc (t+_),g.time,g.output] at w
    rw [Form.delay,bit,total,bit,Nat.mul_succ,Nat.mul_succ,Nat.mul_add]
    unfold Form.delay at w
    rw [show n+(g.width*j+g.width)=n+g.width*j+g.width by omega]
    rw [show t+(g.base*j+g.base+(g.delta*total v a j+g.delta*(Logic.output (bit v a j) (v j)).toNat))=
      t+(g.base*j+g.delta*total v a j)+(g.base+g.delta*(Logic.output (bit v a j) (v j)).toNat) by omega]
    exact w

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
