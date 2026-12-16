import Rule30.TrackLandingWindow

namespace Rule30.TrackLanding
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open Latch (table)
open TrackTriplet (init first moment arm samples stream rest arrival pulses)
open TrackChime (adjust)
open TrackOrigin (board literal)
open TrackUniform (row tick bit pin stepSize turn gate retry base)
open TrackChime.Beat (Routed)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

theorem power (P w : Word) (i : Nat) :
    ∃k,stride P w i=140*2^k := by
  refine ⟨(TrackUniform.pack w).length+1+(192*P.length+284)+3*i,?_⟩
  rw [stride,TrackUniform.stepSize,TrackUniform.period,TrackTriplet.ticks,
      ←Nat.pow_add,←Nat.pow_add]

/-- 140, the extra time per retry in units of S·8^i, is invertible
modulo 143. So is every power of two. -/
private theorem solve (k : Nat) (x : Int) :
    ∃s : Slot,∀r : Slot,(140*(2:Int)^k*r.val)%143=x%143 ↔ r=s := by
  induction k generalizing x with
  | zero =>
    refine ⟨⟨((95*x)%143).toNat,by omega⟩,?_⟩
    intro r
    rw [Int.pow_zero,Int.mul_one,Fin.ext_iff]
    dsimp only
    omega
  | succ k ih =>
    obtain ⟨s,a⟩ := ih (72*x)
    refine ⟨s,fun r=>?_⟩
    rw [←a r,Int.pow_succ,←Int.mul_assoc,Int.mul_right_comm _ 2]
    omega

theorem unique (P w : Word) (i : Nat) (x : Int) :
    ∃s : Slot,∀r : Slot,site P w i r%143=x%143 ↔ r=s := by
  obtain ⟨k,h⟩ := power P w i
  obtain ⟨s,f⟩ := solve k (x-pin P w i-↑(stride P w i)*24)
  refine ⟨s,fun r => ?_⟩
  rw [←f r,site,delay,h]
  simp only [Int.natCast_mul,Int.natCast_pow,Int.natCast_add,
    show ((140:Nat):Int)=140 from rfl,show ((2:Nat):Int)=2 from rfl,
    show ((24:Nat):Int)=24 from rfl,
    Int.mul_add]
  omega

end Rule30.TrackLanding
