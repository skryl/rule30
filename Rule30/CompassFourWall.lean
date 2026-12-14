import Rule30.CompassFourRead
import Rule30.WatchedLoop

/-!
The four-bit controller can use a protected period-seven left
background. In physical space two neighboring cells of this
background agree forever. In the frame of the controller, every
power-of-two number of complete register returns introduces a
disagreement somewhere to its left.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall
open Ruler
open Plan.Packed (pack pack_bit)

def payload := pack (fun i => layout key start (i+1)) 53

def base : Row := fun j => Watched.row payload (j+1)

/-- The controller itself supplies every bit of the protected
prefix. There are no spacer cells between the two constructions. -/
theorem locked : Watched.Locked payload := by
  apply Watched.armed
  change payload % 2^8=82
  apply Nat.eq_of_testBit_eq
  intro i
  rw [payload,Nat.testBit_mod_two_pow,pack_bit]
  by_cases h : i<8
  · have e : ∀ j : Fin 8, layout key start (j.val+1)=(82:Nat).testBit j.val := by
      decide +kernel
    rw [decide_eq_true h,decide_eq_true (show i<53 by omega)]
    exact e ⟨i,h⟩
  have ht := Nat.pow_le_pow_right (by decide : 0<2) (show 8≤i by omega)
  simp [h,Nat.testBit_lt_two_pow (x:=82) (i:=i) (by omega)]

theorem ready : Ready base key start := by
  intro i
  cases i with
  | zero =>
    rw [base,show ((↑(0:Nat):Int)+1)=1 by decide,Watched.row,Watched.edge]
    simp only [Nat.testBit_shiftLeft,decide_eq_false (show ¬1≤0 by decide),Bool.false_and]
    rfl
  | succ i =>
    rw [base,show (↑(i+1:Nat):Int)+1=2+↑i by omega,Watched.read,payload,pack_bit]
    by_cases h : i<53
    · simp [h]
    simp [h,layout.blank key start (i+1) (by omega)]

theorem shifted (t : Nat) (j : Int) :
    run base t j=run (Watched.row payload) t (j+1) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    rw [show j-1+1=j+1-1 by omega,show j+1+1=j+1+1 by omega]

theorem stable (t : Nat) (j : Int) (hj : j≤ -1) :
    run base t j=Watched.wall t (j+1) := by
  have small (w u : Nat) (hu : u<4) :
      run (Watched.row w) u (j+1)=Watched.wall u (j+1) := by
    have h : j+1≤0 := by omega
    rw [Watched.row]
    match u with
    | 0 => exact Watched.left _ _ h
    | 1 =>
      rw [run,run,Watched.one _ _ (by simp [Nat.testBit_shiftLeft]),Watched.left _ _ h]
    | 2 =>
      rw [run,run,run,Watched.one _ _ (by simp [Nat.testBit_shiftLeft]),
        Watched.one _ _ (by intro g;omega),Watched.left _ _ h]
    | 3 =>
      rw [run,run,run,run,Watched.one _ _ (by simp [Nat.testBit_shiftLeft]),
        Watched.one _ _ (by intro g;omega),Watched.one _ _ (by intro g;omega),
        Watched.left _ _ h]
    | _+4 => omega
  rw [shifted,show t=4*(t/4)+t%4 by omega,run_add,Watched.orbit (locked.live _),
    small _ _ (by omega)]
  unfold Watched.wall
  rw [show t%4%4=(4*(t/4)+t%4)%4 by omega]

/-- This fixed physical pair has identical traces at all ticks. -/
theorem equal (t : Nat) : run base t (-5)=run base t (-4) := by
  rw [stable _ _ (by decide),stable _ _ (by decide)]
  rfl

def snap (n : Nat) := frame base (512*n)

theorem snap.ready (n : Nat) : Ready (snap (16*n)) key start := by
  induction n with
  | zero => simp only [snap,Nat.mul_zero,origin];exact Wall.ready
  | succ n ih =>
    have a := ih.forever 16
    rw [period] at a
    rw [Nat.mul_succ,snap,Nat.mul_add,add]
    exact a

theorem snap.left (n : Nat) (j : Int) (h : j≤ -1-512*(n:Int)) :
    snap n j=Watched.wall 0 (j+512*(n:Int)+1) := by
  rw [snap,frame,stable _ _ (by omega),Watched.wall,Watched.wall,
    show (512*n)%4=0 by omega]
  simp

theorem snap.right (n : Nat) (j : Int) (h : 54≤j) : snap n j=false := by
  have a := Wall.ready.forever n j.toNat
  rw [layout.blank _ _ _ (by omega),Int.toNat_of_nonneg (by omega)] at a
  exact a

theorem residue (i : Nat) :
    (8192*2^i)%7=1 ∨ (8192*2^i)%7=2 ∨ (8192*2^i)%7=4 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_mod]
    rcases ih with h|h|h <;> rw [h] <;> decide

def extra (i : Nat) := if (8192*2^i)%7=4 then 2 else 0
def limit (i : Nat) := 0+8192*2^i+extra i

/-- The frame shift is never a multiple of seven at these ticks.
A computable site in the shifted tail witnesses the disagreement. -/
theorem changed (i : Nat) :
    snap (16*2^i) (-1-↑(limit i))≠base (-1-↑(limit i)) := by
  have left : (-1:Int)-↑(limit i)≤ -1-512*↑(16*2^i:Nat) := by unfold limit;omega
  have a := stable 0 (-1-↑(limit i)) (by omega)
  rw [run] at a
  rw [snap.left _ _ left,a,show 512*↑(16*2^i:Nat)=(↑(8192*2^i:Nat):Int) by omega]
  have wall (q : Nat) (h : q%7=1 ∨ q%7=2 ∨ q%7=4) :
      let e := if q%7=4 then 2 else 0
      Watched.wall 0 (-1-↑(0+q+e:Nat)+q+1)≠Watched.wall 0 (-1-↑(0+q+e:Nat)+1) := by
    dsimp only [Watched.wall]
    split
    · rw [show (((-1:Int)-↑(0+q+2:Nat)+q+1)%7).toNat=5 by omega,
        show (((-1:Int)-↑(0+q+2:Nat)+1)%7).toNat=1 by omega]
      decide
    rw [show (((-1:Int)-↑(0+q+0:Nat)+q+1)%7).toNat=0 by omega]
    have u : (((-1:Int)-↑(0+q+0:Nat)+1)%7).toNat=5 ∨
        (((-1:Int)-↑(0+q+0:Nat)+1)%7).toNat=6 := by omega
    rcases u with e|e <;> rw [e] <;> decide
  exact wall _ (residue i)

end Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall
