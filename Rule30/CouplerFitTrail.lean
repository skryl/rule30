import Rule30.CouplerFitSignal

/-! For the labelled comparison the first age-only fit is a
member of Trail with an extension depending on length alone. -/
namespace Rule30.Coupler.Corridor.Fit
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 420000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase
open Trail (rankAt)

open Trail (input records)

def extension (n r : Nat) := (gate n r-2^(30*n+100)-28)/66

variable (w : Word) (a b : Bool) (r : Nat)

theorem parity (n r : Nat) : gate n r=2^(30*n+100)+28+66*extension n r := by
  have g := gateMod n r
  have h : 2^(30*n+100)%33=1 := by
    rw [show 30*n+100=10*(3*n)+100 by omega,Trail.repeatMod]
  have e : 2^(30*n+100)%2=0 := by
    rw [show 30*n+100=30*n+99+1 by omega,Nat.pow_succ];omega
  have y : gate n r%2=0 := by
    rw [gate,show 30*n+107+10*r=30*n+106+10*r+1 by omega,Nat.pow_succ];omega
  have u : 2^(30*n+100)*128≤gate n r := by
    rw [show 128=2^7 by decide,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega : 30*n+100+7≤30*n+107+10*r)
  have o := Nat.two_pow_pos (30*n+100)
  unfold extension
  omega

theorem label : index (input w a b)=w.length := by
  rw [index,input,ForwardLoom.Bobbin.Fifo.load.length,Trail.lineSize]
  omega

theorem correction : shift (launch 0 (input w a b))=23*a.toNat+5*b.toNat := by
  rw [shift,Nat.add_mod,Nat.mul_mod,Trail.ageMod]
  cases a <;> cases b <;> decide +kernel

theorem agrees : multiple w.length (launch 0 (input w a b)) r=
    Trail.weight w.length a b (extension w.length r) := by
  rw [multiple,correction,parity,Trail.weight]
  omega

theorem sameAge : duration (input w a b) r=Trail.duration w a b (extension w.length r) := by
  rw [duration,elapsedAt,label,agrees,step];rfl

theorem sameDepth : depth (input w a b) r=Trail.depth w a b (extension w.length r) := by
  change 2^74*duration (input w a b) r/33=_
  rw [sameAge];rfl

theorem sameRow :
    (code r).row (input w a b)=Trail.row w a b (extension w.length r) := by
  rw [encoded,row,sameDepth]
  unfold upper center
  rw [sameDepth,label]
  rfl

theorem exact :
    Column.detects ((code r).row (input w a b)) ↔ ∃ i,
      halted (iterateSource next (initial source (input w a b)) i) := by
  rw [sameRow];exact Trail.detects ..

theorem afterEmpty (h : Trail.expires w a b) :
    2048*moment (records w a b) (Trail.exhaust w.length a)<length (depth (input w a b) r) := by
  rw [sameDepth]
  exact Trail.afterEmpty w a b _ h

theorem alignedRead :
    let u := input w a b
    let n := w.length
    let s := duration u r
    good u r (depth u r) s ∧
    (∀ d k,good u r d k → s≤k) ∧
    view u r s (q.tap (rankAt n+1))=(a==b) ∧
    (Trail.atStep w a b (Trail.date n)).head?=some (a==b) := by
  obtain ⟨v,h,_⟩ := Trail.generated w a b
  refine ⟨(earliest ..).1, fun d k g => ((earliest ..).2 d k g).2,?_,?_⟩
  · dsimp only
    have z := raw (input w a b) r 0
    dsimp only at z
    rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero,label] at z
    have t := selectedBit (input w a b) r
    rw [label,←encoded,sameRow,sameDepth] at t
    simp only [Nat.add_zero] at z
    rw [z,←t]
    exact Trail.arrival ..
  dsimp only
  rw [h];rfl

end Rule30.Coupler.Corridor.Fit
