import Rule30.QueueVetoLastSingle

/-! A comparison can remain valid at any delayed launch, yet
using it away from launches gives unbounded false positives.
The route condition cannot simply be removed. -/
namespace Rule30.QueueVeto.Last
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open CTS (Program Config initial next halted)
set_option maxRecDepth 8192
open Queue.Tower.Sentry.Canal (Lower wall wall_read)
open Ruler (frame)
open Copper.GuardFork (Socket)
open Queue.Binary (Loaded)

variable {p : Program} {w : Word} {j t : Nat}

theorem dated (g : Route p (clock p w) j t) (s : Nat) :
    seen p w j t s ↔ epoch w+t=9*2^j := by
  constructor
  · intro h
    have q := ((shaped p w j).exact.2).mpr ((authentic g s).mp h)
    rw [launch g,q,age,show 2*body [true]+5=9 from rfl,Nat.mul_comm]
  intro h
  have f : epoch w+t=2^j+2^(j+3)*1 := by rw [h,Nat.pow_add];omega
  rw [seen,rawPair,rawPair,f,
    periodicSample (i:=j+1) (by omega),periodicSample (i:=j+2) (by omega)]

theorem spurious (p : Program) (w : Word) (j s b : Nat) :
    ∃t,b<t ∧ seen p w j t s ∧ short p w j t s ∧ ¬Route p (clock p w) j t := by
  let k := epoch w+b+2
  let n := 2^j+2^(j+3)*k
  have h : epoch w+b<n := by
    have := Nat.le_mul_of_pos_left k (Nat.two_pow_pos (j+3))
    unfold n
    unfold k at *
    have := Nat.two_pow_pos j
    omega
  have v : 9*2^j<n := by
    have z := Nat.mul_le_mul_left (2^(j+3)) (show 2≤k by unfold k;omega)
    unfold n
    rw [Nat.pow_add] at z ⊢
    have := Nat.two_pow_pos j
    omega
  have f : epoch w+(n-epoch w)=2^j+2^(j+3)*k := Nat.add_sub_of_le (by omega : epoch w≤n)
  have a : seen p w j (n-epoch w) s := by
    rw [seen,rawPair,rawPair,f,
      periodicSample (i:=j+1) (by omega),periodicSample (i:=j+2) (by omega)]
  refine ⟨_,by omega,a,congrArg Prod.snd a,?_⟩
  intro g
  have e := (dated g s).mp a
  omega

end Rule30.QueueVeto.Last
