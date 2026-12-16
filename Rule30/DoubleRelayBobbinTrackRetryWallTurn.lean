import Rule30.DoubleRelayBobbinTrackRetryWallEdit

/-! On the low versus empty test, a single change at emission alters
both the verdict and the very next hold. The changed data alter the
future path of the observer on the ordinary Rule 30 trajectory. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (p : CTS.Program)
local notation "Q" => Queue.panel p

theorem book_injective {t v u : Nat} (e : book p t v=book p t u) : v=u := by
  have x := extent_book p t v
  rw [e,extent_book] at x
  have u1 : extent p u=extent p v := by rw [extent,extent,x]
  rw [book,book,u1] at e
  omega

theorem amount {t : Nat} (h : Sparse.Single.passed t=true) (b : Bool) :
    (Rail.Seek.finish p t (true,b)).2=t+2^(3*Sparse.Single.address t)*(if b then 7 else 3) := by
  have g : 0<(Q).P := (Q).e.positive _
  have x := Nat.pow_succ 2 (3*Sparse.Single.address t)
  cases b <;>
    simp [Rail.Seek.finish,Sparse.Single.load,h,Sparse.Single.late,Rail.Double.step,
      Rail.Double.finish,Rail.decode,Sparse.Single.save,Sparse.Single.cursor,
      Reader.move,Reader.payload,Reader.stride,Queue.skip,←Nat.mul_add,Nat.mul_div_cancel_left _ g] <;>
    omega

variable (w : Word) (n : Nat)
local notation "X" => Encoding.row (Queue.code p) w
local notation "Y" => changed p w n Channel.late
local notation "K" => Queue.Diagonal.date p (3*n+2)
local notation "U" => visit p (run X) K
local notation "T" => Sparse.Single.record p 0 w n
local notation "F" => Rail.record p X
local notation "A" => Rail.Double.reg p Rail.Double.simple F n
local notation "M" => Rail.Double.measure p Rail.Double.simple F n A

theorem normal :
    readout p U (ray (run X) K)=some (M).2 := by
  rw [contact_eq p w _ (by rw [projected];exact seeking p w _),projected]
  exact Rail.Seek.detected p w n .late (Or.inr rfl)

theorem update {Z : World} {b : Bool}
    (e : visit p Z K=U) (y : readout p U (ray Z K)=some b) :
    let r := Rail.Seek.finish p T ((M).1,b)
    result p Z K=some r.1 ∧ hold p Z (K+1)=(Q).P*book p (U).date r.2 := by
  simp only [result,hold,visit,e,take,y,projected,(Rail.Seek.stage p w n).2.2,
    Rail.Seek.take,start,move,and_self]

theorem low (l : w.length<n) : result p Y K=some (Sparse.swap (tape p w n).head?) := by
  have e : visit p Y K=U := untouched p w n .late (Nat.le_refl _)
  have y : readout p U (ray Y K)=some (!(M).2) := by
    rw [←e]
    exact opposite p w n .late (Nat.le_of_lt l) (Or.inr rfl)
  have b := Rail.Double.generated_pair w (Rail.Double.available p) (Nat.le_of_lt l)
  dsimp only at b
  rw [(update p w n e y).1,←b]
  simp only [Rail.Seek.finish,(Rail.Seek.unpack p w n).1,(Rail.Seek.unpack p w n).2,
    Rail.Double.after_input w (Rail.Double.available p) l,Rail.Double.step,Rail.Double.finish]
  generalize Rail.Double.measure p Rail.Double.simple F n _=v
  cases v with
  | mk x y => cases x <;> cases y <;> rfl

theorem rescheduled (l : w.length<n) (a : (tape p w n).head?≠some true) :
    hold p Y (K+1)≠hold p (run X) (K+1) := by
  have e : visit p Y K=U := untouched p w n .late (Nat.le_refl _)
  have y : readout p U (ray Y K)=some (!(M).2) := by
    rw [←e]
    exact opposite p w n .late (Nat.le_of_lt l) (Or.inr rfl)
  have h : (M).1=true := by
    cases c : (M).1 with
    | true => rfl
    | false => exact False.elim (a ((Rail.Double.generated_high w
        (Rail.Double.available p) (Nat.le_of_lt l)).mp c))
  have g := (Sparse.Single.unpack p 0 w n).2.2.mpr l
  rw [(update p w n e y).2,(update p w n rfl (normal p w n)).2,h,amount p g,amount p g]
  intro x
  have j := book_injective p (Nat.eq_of_mul_eq_mul_left (show 0<(Q).P from (Q).e.positive _) x)
  have := Nat.two_pow_pos (3*Sparse.Single.address T)
  cases b : (M).2 <;> rw [b] at j <;> simp at j <;> omega

end Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
