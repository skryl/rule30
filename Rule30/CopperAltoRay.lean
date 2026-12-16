import Rule30.CopperAltoDrift
import Rule30.CompassQueueFastRun

/-! Search a finite initial interval for the different ray supplied by each idle span. A stable eastern program and an active western meter together support one unbounded moving Queue clock. -/
namespace Rule30.Copper.Alto
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

def lag (x : Row) (t : Nat) (k : Nat) :=
  Ruler.frame x t (11-↑k) ^^ x (11-↑k)

def seek (x : Row) (r : Nat → Nat) (t : Nat) :=
  Odometer.first (lag x t) (11+depth r (t/524288))

theorem located {r : Nat → Nat} (h : ready x u m) (b : spaced u r)
    {t : Nat} (a : 524288 ∣ t) (l : 0<t)
    (e : ∀i≥11,Ruler.frame x t i=x i) :
    Rightmost (Ruler.frame x t) x (11-↑(seek x r t)) := by
  obtain ⟨d,rfl⟩ := a
  let t := 524288*d
  obtain ⟨_,g,w⟩ := Odometer.first_spec (lag x t) (11+depth r (t/524288))
  have upper (i : Int) (y : 11-↑(seek x r t)<i) : Ruler.frame x t i=x i := by
    by_cases q : i≤11
    · have s : lag x t (11-i).toNat=false :=
        g _ (show (11-i).toNat<seek x r t by omega)
      rw [lag,show (11:Int)-↑(11-i).toNat=i by omega] at s
      exact (by decide : ∀a b : Bool,(a ^^ b)=false → a=b) _ _ s
    exact e _ (by omega)
  refine ⟨?_,upper⟩
  intro eq
  have z : seek x r t=11+depth r d := by
    have c : lag x t (seek x r t)=false := by rw [lag,eq,Bool.xor_self]
    have f : t/524288=d := Nat.mul_div_cancel_left _ (by decide)
    exact (w c).trans (by rw [f])
  apply changes h b d (by omega)
  intro i hi
  by_cases k : i= -↑(depth r d)
  · rw [show i=11-↑(seek x r t) by omega]
    exact eq
  exact upper _ (by omega)

structure Carrier where
  row : Row
  bits : Nat → Bool
  delays : Nat → Nat
  period : Nat
  ground : ready row bits (Meter.slot 0)
  spaces : spaced bits delays
  positive : 0<period
  aligned : 524288 ∣ period
  stable : ∀i≥11,Ruler.frame row period i=row i

namespace Carrier
variable (c : Carrier)

theorem higher (n : Nat) (i : Int) (l : 11≤i) :
    Ruler.frame c.row (c.period*n) i=c.row i := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,Ruler.add,Ruler.same c.stable _ _ l,ih]

theorem bound (j : Nat) :
    Ruler.frame (Ruler.frame c.row 1) (c.period*2^j) (11-↑(seek c.row c.delays (c.period*2^j))) ≠
      Ruler.frame c.row 1 (11-↑(seek c.row c.delays (c.period*2^j))) := by
  have a := located c.ground c.spaces (Nat.dvd_mul_right_of_dvd c.aligned (2^j))
    (Nat.mul_pos c.positive (Nat.two_pow_pos _)) (c.higher _)
  rw [←Ruler.add,Nat.add_comm,Ruler.add]
  exact (Ruler.front a 1).1

def clock : Queue.Fast.Clock where
  x := Ruler.frame c.row 1
  d := 11
  P := c.period
  E := 0
  H i h := by
    rw [←Ruler.add,Nat.add_comm,Ruler.add]
    exact Ruler.same c.stable _ _ h
  B j := seek c.row c.delays (c.period*2^j)
  L := c.bound

theorem clockAt (k : Nat) :
    c.clock.row k=Ruler.frame c.row (c.period*k+1) := by
  rw [Nat.add_comm,Ruler.add]
  rfl

end Carrier

end Rule30.Copper.Alto
