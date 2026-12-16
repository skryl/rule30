import Rule30.DoubleRelayBobbinTrackSoloPulseHeader

/-! Two inputs with opposite halting outcomes, arbitrary extra distance and a shared western pulse. The first generated heads have opposite values. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace PulseLatch
open Drift (pack)
open Locator.Probe (east beginAt begin_iff)
open Retry.Sparse (emission)

def start (b : Bool) := CTS.initial p (input b)

theorem loop (n : Nat) :
    iterateSource CTS.next (start true) (n+3)=iterateSource CTS.next (start true) (n+1) := rfl

theorem live : ∀n,¬CTS.halted (iterateSource CTS.next (start true) n)
  | 0 => by intro h;cases h
  | 1 => by intro h;cases h
  | 2 => by intro h;cases h
  | n+3 => by rw [loop]; exact live (n+1)

theorem halts (b : Bool) : Halts CTS.next CTS.halted (start b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨5,rfl⟩ rfl
  exact iff_of_false (fun ⟨n,h⟩ => live n h) (by decide)

theorem states (b : Bool) :
    Retry.tape p (input b) 2=if b then [false,true,false] else [true,false] := by
  cases b <;> rfl

theorem head (b : Bool) :
    (Retry.tape p (input b) 2).head?=some (!b) := by
  cases b <;> rfl

def label (u : Word) : Word := [false,false,true,false,false,true]++u
def install (u : Word) (b : Bool) := Moor.board p (label u) (input b)
def left (u : Word) : Int := -537952269-↑(4294967296*pack u)
def quiet (u : Word) (b : Bool) :=
  (if b then 536150016 else 536215552)+4294967296*pack u
def tickAt (u : Word) (b : Bool) := quiet u b+44
def emits (b : Bool) := if b then 324157440 else 41074688

theorem address (u : Word) : pack (label u)=32832+262144*pack u := by
  simp only [label,List.cons_append,List.nil_append,Drift.pack,Bool.toNat_true,
    Bool.toNat_false]
  omega

theorem fits (u : Word) (b : Bool) : Moor.Fits (label u) (input b) := by
  rw [Moor.Fits,address]
  cases b <;> simp [input,Queue.body,Bool.toNat] <;> omega

theorem align (u : Word) (b : Bool) :
    Moor.release p (label u) (input b)=quiet u b ∧ Moor.west p (label u)=left u := by
  have y := Moor.silence p (fits u b)
  rw [P,address] at y
  rw [Moor.west,P,g,address,quiet,left]
  cases b <;> simp [input,Queue.body,Bool.toNat] at y ⊢ <;> omega

theorem timings (b : Bool) :
    emission p (input b) 2 .head=emits b := by
  have y := Retry.timing p (input b) 2
  change _ ∧ Retry.elapsed p (input b) 2+(Queue.panel p).P*Queue.launch _ _=
    (Queue.panel p).P*Queue.launch _ (Retry.tape p (input b) 2) at y
  rw [P,states] at y
  rw [emission,P]
  cases b <;> simp [emits,input,Queue.formula,Queue.body,Bool.toNat,Retry.due] at y ⊢ <;>
    omega

theorem together (u : Word) :
    Center.Edge (install u true) (left u) ∧ Center.Edge (install u false) (left u) ∧
    ∀t,Carrier.Agree (left u+14)
      (Carrier.ray (install u true) t) (Carrier.ray (install u false) t) := by
  have k : Moor.width p=14 := by rw [Moor.width,payload];rfl
  rw [←(align u true).2]
  exact ⟨Moor.edge p (fits u true),Moor.edge p (fits u false),fun t =>
    by simpa only [k] using Moor.common p (fits u true) (fits u false) t⟩

theorem unbounded (k : Nat) :
    ∃u,∀b,k≤quiet u b := by
  refine ⟨List.replicate k false++[true],fun b => ?_⟩
  have a := Drift.tall (List.replicate k false)
  rw [List.length_replicate] at a
  have z := Nat.lt_two_pow_self (n:=3*k)
  unfold quiet
  omega

end PulseLatch

end Rule30.DoubleRelay.Bobbin.Track.Solo
