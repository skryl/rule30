import Rule30.DispatchSupply
import Rule30.Motion

/-!
Install an arbitrary left half-line at a future tick, without
observing the data on the right. Only two boundary histories up to
the previous tick must be common to all the allowed input rows.
-/
namespace Rule30.Rotor.Front.Pair.RaySupply
open Ruler
open Motion (Tape Left)

structure Supply where
  ray : Int
  ticks : Nat
  near : Tape
  far : Tape

namespace Supply

def Boundary (s : Supply) (x : Row) : Prop := ∀ t<s.ticks,
    frame x t s.ray=s.near t ∧ frame x t (s.ray+1)=s.far t

def stream (s : Supply) (w : Tape) : Nat → Tape
  | 0 => s.far
  | 1 => s.near
  | i+2 => Dispatch.makeColumn s.ticks (w i) (stream s w (i+1)) (stream s w i)

def load (s : Supply) (x : Row) (w : Tape) : Row := fun j =>
  if j<s.ray then stream s w (s.ray+1-j).toNat 0 else x j

variable {s : Supply} {x y : Row} {t : Nat}

theorem free (s : Supply) (x : Row) (w : Tape) (t : Nat) (j : Int) (lo : s.ray≤j) :
    frame (s.load x w) t j=frame x t j :=
  Ruler.same (a:=s.ray) (fun _ h => if_neg (by omega)) _ _ lo

theorem fixed (s : Supply) (x y : Row) (w : Tape) (j : Int) (lt : j<s.ray) :
    s.load x w j=s.load y w j := by rw [load,load,if_pos lt,if_pos lt]

theorem stream_at (h : s.Boundary x) (w : Tape) (le : t≤s.ticks) (d : Nat) :
    frame (s.load x w) t (s.ray-1-d)=s.stream w (d+2) t := by
  induction t generalizing d with
  | zero =>
    rw [origin,load,if_pos (by omega),
      show (s.ray+1-(s.ray-1-d)).toNat=d+2 by omega]
  | succ t ih =>
    have prev (j : Nat) : frame (s.load x w) t (s.ray+1-j)=s.stream w j t := by
      match j with
      | 0 =>
        rw [Int.natCast_zero,Int.sub_zero,free _ _ _ _ _ (by omega),stream]
        exact (h _ le).2
      | 1 =>
        rw [Int.natCast_one,Int.add_sub_cancel,free _ _ _ _ _ (by omega),stream]
        exact (h _ le).1
      | j+2 =>
        rw [show s.ray+1-↑(j+2:Nat)=s.ray-1-j by omega]
        exact ih (by omega) j
    rw [Ruler.add,tick,ih (by omega),
      show s.ray-1-d+1=s.ray+1-↑(d+1:Nat) by omega,
      show s.ray-1-d+2=s.ray+1-d by omega,prev,prev]
    conv => rhs;rw [stream,Dispatch.makeColumn.step _ _ _ _ le]
    rw [stream]

theorem deliver (h : s.Boundary x) (w : Tape) :
    Left (run (s.load x w) s.ticks) (s.ray+s.ticks-1) w := by
  intro i
  have a := stream_at h w (Nat.le_refl _) i
  rwa [frame,stream,Dispatch.makeColumn.end_at,
    show s.ray-1-i+s.ticks=s.ray+s.ticks-1-i by omega] at a

end Supply
end Rule30.Rotor.Front.Pair.RaySupply
