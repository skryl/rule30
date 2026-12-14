import Rule30.CompassPalette
import Rule30.CompassTrip

/-!
A selectable tap of the changing wake. Its time is independent of
both the input row and the value to be read. No state of the
trailing region is assumed, beyond the standard five marker bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Palette
open Ruler
open Motion (Tape Left)
open Dispatch (makeColumn)
open FiniteDriver (Machine)

def length (n : Nat) := 2+9*n
def tick (n : Nat) := 220+10*n
def ray (n : Nat) : Int := -2-9*n
def site (n : Nat) : Int := 223+n
def head (i : Nat) := stock 0 (-1-i)
def trace (n i u : Nat) :=
  if u<tick n then stock u (ray n+i)
  else (if i=0 then 21 else 11 : Nat).testBit (u-tick n)

def column (n : Nat) (w : Tape) : Nat → Tape
  | 0 => trace n 1
  | 1 => trace n 0
  | i+2 => makeColumn (tick n+5) (arm w i) (column n w (i+1)) (column n w i)

def load (n : Nat) (w : Tape) (i : Nat) :=
  if i<length n then head i else column n w (i-length n+2) 0

def machine (n : Nat) :=
  (Machine.delay head (length n)).comp
    ((Driver.rewind (trace n 0) (trace n 1) (tick n+5)).comp Driver.armCode)

theorem delayed (n : Nat) : (machine n).delayed :=
  (Machine.delay_pos _ (by unfold length;omega : 0<length n)).comp _

theorem machine_ok (n : Nat) (w : Tape) : (machine n).run w=load n w := by
  have e := Driver.realize (column n w) (arm w) (tick n+5) (fun i => by rw [column])
  rw [show column n w 1=trace n 0 by rw [column],
      show column n w 0=trace n 1 by rw [column]] at e
  rw [machine,Machine.combine,Machine.combine,Driver.arm_ok,e]
  funext i
  rw [Machine.delay_ok,load]

def Active (n : Nat) (w : Tape) (x : Row) := Ready 1 (load n w) x

def answer (x : Row) (n : Nat) := ! Cases.read (Compass.full false x) 197 (22+n)

variable {x : Row} {n i u : Nat} {w : Tape}

theorem Active.lane (h : Active n w x) : Lane .right (Compass.full false x) 0 197 :=
  h.1.noKick

theorem Active.same (h : Active n w x) (t : Nat) (j : Int) (lo : ray n≤j) :
    frame x t j=frame (Compass.full false x) t j := by
  apply Ruler.same (a:=ray n) _ _ _ lo
  intro k hk
  rw [Compass.full,Bool.false_and,Bool.xor_false]
  split
  · have e := h.2 (-1-k).toNat
    unfold ray at hk
    rwa [show (-1:Int)-↑(-1-k).toNat=k by omega,load,if_pos (by unfold length;omega),
      head,show (-1:Int)-↑(-1-k).toNat=k by omega] at e
  rfl

theorem Active.side (h : Active n w x) (hi : i<2) (lo : u<tick n+5) :
    frame x u (ray n+i)=trace n i u := by
  rw [h.same _ _ (by omega),trace]
  obtain ⟨a,r⟩ := Lane.right h.lane (22+n)
  rw [show 10*(22+n)=tick n by unfold tick;omega,
      show (197:Int)-9*↑(22+n:Nat)=ray n+1 by unfold ray;omega] at a r
  split
  · exact (r _ (by omega) _ (by omega)).trans (by rw [Nat.zero_add])
  have e := Cases.history (j:=u-tick n) a (by omega) hi
  rwa [←add,show tick n+(u-tick n)=u by omega,Int.add_sub_cancel] at e

theorem Active.inputs (h : Active n w x) :
    run x (tick n+4) (site n-1)=true ∧ run x (tick n+4) (site n)=false ∧
    run x (tick n+4) (site n+1)=(!answer x n) ∧
    run x (tick n+5) (site n)=answer x n := by
  obtain ⟨a,b,c,d⟩ := Cases.raw_step (Lane.right h.lane (22+n)).1
  rw [←add,show 10*(22+n)=tick n by unfold tick;omega,
      show (197:Int)-9*↑(22+n:Nat)=ray n+1 by unfold ray;omega] at a b c d
  rw [Int.add_sub_cancel] at a d
  rw [←h.same _ _ (by omega),frame,show ray n+↑(tick n+4:Nat)=site n-1 by
    unfold ray site tick;omega] at a
  rw [←h.same _ _ (by omega),frame,show ray n+1+↑(tick n+4:Nat)=site n by
    unfold ray site tick;omega] at b
  rw [←h.same _ _ (by omega),frame,show ray n+1+1+↑(tick n+4:Nat)=site n+1 by
    unfold ray site tick;omega] at c
  rw [←h.same _ _ (by omega),frame,show ray n+↑(tick n+5:Nat)=site n by
    unfold ray site tick;omega] at d
  rw [answer,Bool.not_not,Cases.read,show 10*(22+n)=tick n by unfold tick;omega,
    show (197:Int)-9*↑(22+n:Nat)=ray n+1 by unfold ray;omega]
  exact ⟨a,b,c,d⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Palette
