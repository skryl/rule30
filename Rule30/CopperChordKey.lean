import Rule30.CopperChordWest

/-! The preperiod and period of one fixed field determine an input-independent bit at site zero. Its returned image at site one rules out every dyadic return. -/
namespace Rule30.Copper.Chord
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Same)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Flare.Focus.Path (state live)
open Binary (age elapsed)
open Diagonal.Packets.Spatial (Determined)


set_option Elab.async false

structure Key where
  floor : Nat
  gap : Nat
  positive : 0<gap
  fixed : ∀k,ref (-1-↑(floor+k+gap))=ref (-1-↑(floor+k))

private theorem periodPos (r : Row) (n w : Nat) : 0<Diagonal.Packets.Spatial.span r n w := Nat.succ_pos _

def key : Key where
  floor := Diagonal.Packets.Spatial.cut ref pace width
  gap := Diagonal.Packets.Spatial.span ref pace width
  positive := periodPos ref pace width
  fixed := determinesWest.repeat

namespace Key
variable (q : Key)

def scale := q.gap*(q.floor+2)
def reach := pace*q.scale
def polarity := !(ref (1-↑q.reach))

theorem many : 0<q.scale := Nat.mul_pos q.positive (by omega)
theorem covers : q.floor+2≤q.reach := by
  have p := Nat.mul_pos (show 0<pace by decide) q.positive
  rw [reach,scale,←Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ p

theorem continued (k t : Nat) :
    ref (-1-↑(q.floor+k+q.gap*t))=ref (-1-↑(q.floor+k)) := by
  induction t with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.add_assoc q.floor k (q.gap*t),q.fixed,←Nat.add_assoc]
    exact ih

theorem distance (j : Nat) : ref (1-↑(q.reach*2^j))=(!q.polarity) := by
  have a := q.covers
  have p := Nat.two_pow_pos j
  have e : q.gap ∣ q.reach := by
    rw [reach,scale]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  obtain ⟨t,f⟩ := Nat.dvd_mul_right_of_dvd e (2^j-1)
  rw [Nat.mul_sub,Nat.mul_one] at f
  have l := Nat.le_mul_of_pos_right q.reach p
  rw [polarity,Bool.not_not,show (1:Int)-↑(q.reach*2^j) =
      -1-↑(q.floor+(q.reach-(q.floor+2))+q.gap*t) by omega,q.continued]
  congr 1
  omega

theorem impossible (b : Bool) (e : Row) (j : Nat) :
    ¬Same (start b q.polarity e) (2^j) (1-↑(q.reach*2^j)) := by
  intro h
  have t := (h.mul q.reach) _ (Int.le_refl _)
  rw [frame,Int.sub_add_cancel,west _ _ _ _ (by
    have := Nat.le_mul_of_pos_right q.reach (Nat.two_pow_pos j)
    have := q.covers
    omega),q.distance] at t
  rw [reach,Nat.mul_assoc,restored _ _ _ _ (Nat.mul_pos q.many (Nat.two_pow_pos j))] at t
  exact (Bool.not_eq_self _).mp t.symm

end Key

end Rule30.Copper.Chord
