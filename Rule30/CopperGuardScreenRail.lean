import Rule30.CopperGuardScreenSearch

/-!
Connection to a fixed two-cell station. An arbitrary cyclic tag
program is permitted here. Its source interpretation must separately
justify the significance of the lower digits, the timing and the
source of the contact. The equation below is only a physical gate.
-/
namespace Rule30.Copper.GuardScreen
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open GuardBobbin (Q cycle)

open Queue.Binary (age)
open Pulse (Word)
open GuardThread (Rail)
open GuardBatch (bias)

structure Setup where
  prog : CTS.Program
  m : Nat
  lo : Nat
  bound : Nat → Nat
  rank : Nat → Nat → Nat
  space : ∀ r h, 25*h+r+2≤rank r h+1

def spec (u : Setup) : Spec where
  m := u.m
  lo := u.lo
  bound := u.bound
  rank := u.rank
  clock k := (GuardFork.Socket.mk u.prog k 0 0).clock
  space := u.space

def plan (u : Setup) := choose (spec u)
def K (u : Setup) := u.rank (plan u).r (plan u).h
def target (u : Setup) (v : Word) := age (K u) (false::v)
def rail (u : Setup) (E : Nat) (v : Word) : Rail :=
  ⟨u.prog,K u,(plan u).p,target u v-E+(plan u).t,(chosen (spec u)).2.2.1⟩

theorem shape (u : Setup) :
    u.lo≤(plan u).r ∧ (plan u).a<(plan u).h ∧
    (plan u).p%4=1 ∧ (plan u).p<cycle (K u) ∧ (plan u).t<cycle (K u) :=
  let e := chosen (spec u)
  ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1⟩

theorem clock (u : Setup) (E : Nat) (v : Word) :
    (rail u E v).clock=(spec u).clock (K u) :=
  GuardThread.freeClock u.prog (K u) ((rail u E v).p*(rail u E v).D)

theorem contact (c : Clock) (k p t : Nat) (v : Word) (e : p%4=1) :
    c.row (bias c k+p*(t+age k (false::v))) (c.tap (k+1))=(!GuardBobbin.raw c k (p*t)) := by
  obtain ⟨z,b,g⟩ := GuardBatch.factor k p e false v
  rw [Nat.mul_add,b,←Nat.add_assoc,←Nat.add_assoc,c.stride,
    g,show decide ((!false).toNat=1)=true from rfl,Bool.xor_true]
  rfl

variable (u : Setup) (E : Nat) (v w : Word) (i : Nat)

theorem value (fit : E≤target u v)
    (load : age 0 w=E+Q^(plan u).a*i) :
    (rail u E v).bit w=(!GuardBobbin.raw ((spec u).clock (K u)) (K u)
      ((plan u).p*((plan u).t+Q^(plan u).a*i))) := by
  have a : age 0 w+(rail u E v).D=((plan u).t+Q^(plan u).a*i)+age (K u) (false::v) := by
    change age 0 w+(target u v-E+(plan u).t)=_+target u v
    omega
  rw [Rail.bit,Rail.latch,clock,a]
  exact contact _ _ _ _ _ (rail u E v).legal

theorem gate (fit : E≤target u v) (load : age 0 w=E+Q^(plan u).a*i)
    (g : i≤u.bound (plan u).r) (b : i%modulus (plan u).r≤u.m) :
    (rail u E v).bit w=false ↔ i%modulus (plan u).r=0 := by
  rw [value u E v w i fit load,Bool.not_eq_false']
  exact (chosen (spec u)).2.2.2.2.2 i g b

theorem alarm (fit : E≤target u v) (load : age 0 w=E+Q^(plan u).a*i)
    (g : i≤u.bound (plan u).r) (b : i%modulus (plan u).r≤u.m) :
    Watched.alarm.eventually ((rail u E v).row w) ↔ i%modulus (plan u).r=0 := by
  rw [Rail.exactAlarm,gate u E v w i fit load g b]

end Rule30.Copper.GuardScreen
