import Rule30.CompassQueueFlareReelFullRay

/-! These four 143-step tables track a moving data cell and up to two western neighbors. The verification checks every transition against Rule 30. At two recurring phases a pair is 00, 01 or absent according to the same convention on both kinds of slot. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

abbrev Frame := Bool × Bool × Bool

def packed : Bool → Bool → Nat
  | false,false => 0x1074d5c392738e38d39ce73c71c739cd53878e3555c3a6ae03c700f1c71ab80f39c39c078e34e38e38e739c1ce1ce1e355539ce4e1d3
  | false,true => 0x70f3939cf1c7075754e38d3839cd5570e7354eaa93879c9d538e7270eae03c69c1d53aa7079ce707549c39c3aa70e9ce70e701e38e7
  | true,false => 0x100c30c32830c94c30c301a28a6186980ca68a28329a25144941864a2986192834500c34c068945301865301a24a0ca0d12834c32832
  | true,true => 0x34506514514530186506894500ca00345125061860068a0d30c30d140328a6180c345001a2530c94c30c06894d145144a6180186186

def table (p b : Bool) (t : Nat) : Frame :=
  let k := 3*(t%143)
  let v := packed p b
  (v.testBit k,v.testBit (k+1),v.testBit (k+2))

def evolve (p : Bool) (t : Nat) (f : Frame) : Frame :=
  let a := bit (bias p+1+40*↑t)
  let b := bit (bias p+2+40*↑t)
  (if p then false else localRule f.1 f.2.1 f.2.2,
    localRule f.2.1 f.2.2 a,localRule f.2.2 a b)

theorem table_start : ∀p b : Bool, table p b 0=
    (if p then false else bit (bias p-2),bit (bias p-1),b) := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem table_check : ∀p b : Bool,∀i : Fin 143,
    table p b (i.val+1)=evolve p i.val (table p b i.val) := by decide +kernel

theorem table_step (p b : Bool) (t : Nat) :
    table p b (t+1)=evolve p t (table p b t) := by
  have h := table_check p b ⟨t%143,by omega⟩
  dsimp only [table,evolve] at h ⊢
  rw [show (t%143+1)%143=(t+1)%143 by omega,show t%143%143=t%143 by omega,
    same (i:=bias p+1+40*↑(t%143:Nat)) (j:=bias p+1+40*↑t) (by omega),
    same (i:=bias p+2+40*↑(t%143:Nat)) (j:=bias p+2+40*↑t) (by omega)] at h
  exact h

def pairOf (p : Bool) (f : Frame) := if p then (f.2.1,f.2.2) else (f.1,f.2.1)
def selectedWord (a : Bool × Bool) := if a.1 then [] else [a.1,a.2]

theorem table_read : ∀p b s : Bool,
    let f := table p b (if s then 126 else 132)
    f.2.2=b ∧ (pairOf p f).1=(!b) ∧
    selectedWord (pairOf p f)=(if b then [false,p] else []) := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
