import Rule30.ForwardSliceProbe

/-!
On a direct walk the program is read before any data probe.
Only the two dimensions are fixed in advance. The length of each
appendant follows from its leading binary place.
-/
namespace Rule30.ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (panel code data body)
open Pulse (Word)
open CTS (Program)

structure Device where
  size : Nat
  bits : Word
  deriving DecidableEq

def load (size d : Nat) (f : Source) : Device :=
  ⟨size,List.ofFn fun i : Fin d => f (d-i.val) (Tally.roll d 1)⟩

def Device.P (r : Device) := Queue.budget r.bits.length 1

def Device.amount (r : Device) (j : Nat) (b : Bool) :=
  if b then 2*Queue.fetch r.size r.bits j else 0

def Device.room (r : Device) (j : Nat) (b : Bool) :=
  3*(((r.amount j b).log2+1)/3)

def device (p : Program) : Device := ⟨p.size,data p⟩

theorem segment (d : Nat) (i : Fin d) (t : Nat) :
    slot (d-i.val) t < span (d+1) :=
  Nat.lt_of_lt_of_le (block ..).2
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : d-i.val+1+1≤d+1+1))

theorem genuine.program {p : Program} {w : Word} {f : Source} (g : genuine p w f) :
    load p.size (data p).length f=device p := by
  have h : Tally.stored (data p).length 1 ((code p).row w)=data p := by
    rw [ForwardQueue.encoded]
    exact Queue.retained _ _
  rw [load,device]
  congr 1
  refine Eq.trans ?_ h
  unfold Tally.stored
  apply congrArg List.ofFn
  funext i
  rw [g,show Queue.stop p-↑((data p).length-i.val:Nat)=↑i.val+1 by
    unfold Queue.stop;omega]

theorem high (b : Bool) (v : Word) : 2^(3*v.length+2) ≤ body (b::v) := by
  induction v generalizing b with
  | nil =>
    rw [body,body,List.length_nil]
    omega
  | cons c v ih =>
    have h := ih c
    rw [body,List.length_cons,Nat.mul_succ,show 3*v.length+3+2=3*v.length+2+3 by omega,
      Nat.pow_add _ _ 3,show 2^3=8 by decide]
    omega

theorem digits (v : Word) : ((body v).log2+1)/3=v.length := by
  cases v with
  | nil => simp [body,Nat.log2]
  | cons b v =>
    have h := high b v
    have n : body (b::v)≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h)
    have a := (Nat.le_log2 n).mpr h
    have c := (Nat.log2_lt n).mpr (Queue.bounded _)
    rw [List.length_cons] at c ⊢
    omega

theorem period (p : Program) : (device p).P=(panel p).P := Nat.mul_one _

theorem instruction (p : Program) (j : Nat) (b : Bool) :
    (device p).amount j b=body (Queue.production p j b) := by
  cases b
  · rfl
  change 2*Queue.fetch p.size (data p) j=body (p.rules (Queue.phase p j))
  rw [Queue.retrieved,Queue.signals,Queue.twice]

theorem room (p : Program) (j : Nat) (b : Bool) :
    (device p).room j b=3*(Queue.production p j b).length := by
  rw [Device.room,instruction,digits]

end Rule30.ForwardSlice
