import Rule30.CopperUnisonRise

/-! The socket, clock period, reference test, launch command and rendezvous are fixed before the branch is supplied. -/
namespace Rule30.Copper.Unison
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program seedTape)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def span (n : Nat) := 2^K n
def first (n : Nat) (b : Bool) :=
  if b then span n*2053-45 else span n*8323-13
def host (P : Word) (n m : Nat) : Socket := ⟨program P,K n,m,0⟩
def beginAt (n : Nat) := first n false
def delay (P : Word) (n : Nat) :=
  bisect (measure (host P n 0) (tape false)) 32 (K n-4) (beginAt n)
def rig (P : Word) (n : Nat) := host P n (delay P n)
def row (P : Word) (n : Nat) (b : Bool) := Chant.board (rig P n) (tape b)

variable (P : Word) (n : Nat)

theorem large : 1024≤span n :=
  Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (show 10≤K n by unfold K;omega)

theorem initial (b : Bool) :
    age 0 (tape b)+first n b=age (K n) (if b then true::List.replicate 9 false else low) := by
  have l := large n
  cases b
  · change 13+(span n*8323-13)=span n*8323
    omega
  change 45+(span n*2053-45)=span n*2053
  omega

theorem mark (m : Nat) (b : Bool) :
    measure (host P n m) (tape b) (first n b)=b := by
  cases b
  · exact sign (host P n m) (tape false) _ (v:=low.tail) (initial n false)
  exact sign (host P n m) (tape true) _ (v:=List.replicate 9 false) (initial n true)

theorem strobe (m : Nat) (b : Bool) :
    (host P n m).strobe (tape b) (K n)=first n b := by
  change age (K n) (now P b (K n)).tape-age 0 (tape b)=_
  rw [liveBit,←initial,Nat.add_sub_cancel_left]

theorem half : 32*2^(K n-4)=2^(K n+1) := by
  rw [show 32=(2:Nat)^5 by decide,←Nat.pow_add,show 5+(K n-4)=K n+1 by unfold K;omega]

theorem sameClock (m : Nat) (u : Word) :
    measure (host P n m) u=measure (host P n 0) u := by
  funext k
  unfold measure Socket.entry Socket.ray Socket.bias
  rw [show (host P n m).clock=(host P n 0).clock from rfl,
    show (host P n m).command=(host P n 0).command from rfl]

theorem setting :
    beginAt n≤delay P n ∧ delay P n+32≤beginAt n+2^(K n+1) ∧
      measure (rig P n) (tape false) (delay P n)=false ∧
      measure (rig P n) (tape true) (delay P n)=true := by
  unfold rig
  rw [sameClock P n (delay P n) (tape false),sameClock P n (delay P n) (tape true)]
  have z := edge (host P n 0) (tape false) (tape true) 32 (K n-4) (beginAt n) rfl
    (half n) (mark P n 0 false)
  dsimp only at z
  rw [show (host P n 0).command=K n from rfl] at z
  unfold delay
  exact z

end Rule30.Copper.Unison
