import Rule30.CopperChantPattern

/-! Choose a single signal date and common board geometry from n and the program alone. The physical contact will be the middle high of cycle n+1. -/
namespace Rule30.Copper.Chant
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
set_option Elab.async false
set_option maxRecDepth 4096

def lengthAt (n : Nat) := 2^K n
def delta (n : Nat) := lengthAt n*2053-517
def rig (P : Word) (n : Nat) : Socket := ⟨program P,K n,delta n,0⟩

variable (P : Word) (n : Nat)

theorem abundant : 1024≤lengthAt n :=
  Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (show 10≤K n by unfold K;omega)

theorem positive : 0<delta n := by unfold delta;have := abundant n;omega

theorem input : age 0 seedTape=517 := rfl

theorem gap : age 0 (extra n)=age 0 seedTape+2^(K n+1) := by
  have y (t : Nat) : body (List.replicate t false)+1=2^t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ,body,Nat.pow_succ,←ih]
      simp [Bool.toNat];omega
  rw [age,age,extra,Queue.Binary.appended,body,Bool.toNat_true,
    show 1+1+2*body (List.replicate (K n-9) false)=2^(K n-8) by
      conv => rhs;rw [←show K n-9+1=K n-8 by unfold K wait;omega,Nat.pow_succ,←y]
      omega,←Nat.pow_add,show seedTape.length+(K n-8)=K n by
        rw [show seedTape.length=8 from rfl];unfold K;omega,Nat.pow_succ]
  omega

theorem stage (j : Nat) :
    current P n true (wait n+j)=iterateSource CTS.next (Track.Latch.seed P) j := by
  change iterateSource CTS.next (Track.Latch.seed P) (40*(n+1)+j)=_
  rw [plus,Track.Latch.cycle]

theorem center :
    (current P n true (K n)).tape=true::List.replicate 9 false := by
  have d := Weave.middleAt (Track.Latch.machine P).compile (false,[false])
  rw [show 8*(false,[false]).2.length=8 from rfl] at d
  rw [K,stage,Track.Latch.seed,show (10:Nat)=8+2 from rfl,plus,d]
  rfl

theorem last :
    (current P n true (K n+10)).tape=seedTape := by
  rw [K,Nat.add_assoc,stage,Track.Latch.seed,show (10:Nat)+10=20 from rfl,Track.Latch.half]
  rfl

theorem afterLast : 12≤(current P n true (K n+11)).tape.length := by
  rw [K,Nat.add_assoc,stage,Track.Latch.seed,show (10:Nat)+11=20+1 from rfl,plus,Track.Latch.half]
  exact (by decide : 12≤19)

theorem meets : (rig P n).Meets seedTape true := by
  refine ⟨liveAll P n true _,List.replicate 9 false,center P n,?_⟩
  change age 0 seedTape+delta n=age (K n) (true::List.replicate 9 false)
  rw [input,age,show 2*body (true::List.replicate 9 false)+5=2053 by decide]
  unfold delta lengthAt
  have t := abundant n
  unfold lengthAt at t
  omega

theorem begins : (rig P n).time seedTape (K n)=(rig P n).tick :=
  congrArg ((rig P n).period * ·) ((rig P n).sync (meets P n))

end Rule30.Copper.Chant
