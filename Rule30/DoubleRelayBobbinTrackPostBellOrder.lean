import Rule30.DoubleRelayBobbinTrackPostBellPlan

/-! Align one actual moving read by whole tap periods. No value
from the selected read enters the extra waiting calculation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell
open Resume (Board Record tick pin bit permit prior)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open TrackTriplet (stream first moment)
open TrackUniform (gate)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def order (c : Clock) (P w : Word) (i : Nat) : Record :=
  let t := tick c P w i
  let k := (pin c P w i-164).toNat
  let δ := wait P w i t k
  ⟨i,t+δ,k+δ,0⟩

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H) (c : Clock) (i : Nat)
include h

theorem shifted (d : c.d=38) :
    let r := order c P w i
    r.site=c.tap (3*i+1)+↑r.date := by
  have a := Resume.roomy c h d i
  rw [pin] at a
  dsimp only [order,Record.site,Post.here,pin]
  omega

theorem value (d : c.d=38) (p : c.P=(gate P w).P) :
    let r := order c P w i
    run c.x r.date r.site=stream P w i := by
  let t := first w+moment P w i+Resume.wait c (3*i)
  let q := turns P w i (tick c P w i) (pin c P w i-164).toNat
  have f : (order c P w i).date=c.P*(t+2^(3*i+2)*q) := by
    change tick c P w i+(gate P w).P*(2^(3*i+2)*q)=_
    rw [Resume.date _ h,Nat.mul_add c.P t,←p]
  have e : c.row t (c.tap (3*i+1))=stream P w i := by
    have a := Resume.read c h i
    rw [bit,pin,Resume.date _ h] at a
    exact a
  dsimp only
  rw [shifted h c i d,f]
  exact (c.periodic t (3*i+2) q _ (c.decrease (3*i+1))).trans e

theorem same {z : Clock} (p : c.P=z.P) (d : c.d=z.d)
    (a : ∀j≥c.tap (3*i+1),c.x j=z.x j) :
    order c P w i=order z P w i := by
  obtain ⟨f,g⟩ := Resume.same c h p d i a
  rw [order,order,f,g]

theorem phaseLock (a : Board P w) :
    (order a.clock P w i).landing%85180=482 := by
  have l : 4∣tick a.clock P w i := by
    rw [Resume.date _ h]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_trans (by decide : 4∣2097152)
      (TrackUniform.lattice P w)) _
  exact phase _ _ _ _ _ l

theorem cost (a : Board P w) (e : a.E≤i) (r : a.R=17036)
    (l : P.length≤i) (b : w.length≤i) :
    (order a.clock P w i).landing≤bound i := by
  have z := monotone l b
  have q : (gate P w).P≤Resume.Cost.period i i :=
    Nat.le_trans (Resume.Cost.grid ..) z.1
  have t := Nat.le_trans (Resume.Cost.time h a i e r) z.2
  have u := Nat.le_trans (waitBound P w i (tick a.clock P w i) (pin a.clock P w i-164).toNat)
    (Nat.mul_le_mul_right _ q)
  have y := Resume.depth a.clock (3*i+1)
  rw [show a.clock.d=38 from rfl] at y
  unfold Record.landing Record.receipt order bound timeCap
  rw [pin] at u ⊢
  dsimp only;omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell
