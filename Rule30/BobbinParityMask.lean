import Rule30.BobbinParityLive

/-! A complete 256-phase signature checked by parallel column arithmetic for the fifteenth tap. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Parity
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open RawCounter (parity mixed)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {a b : Bool} {u v w : Word} {i j k m n p q r s t : Nat}

def column :=
  let e := Queue.Fast.Film.grid (Contact.bits true true) 59 24
  e.col 59 ||| e.col 58

def foldColumn (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 =>
    let v := foldColumn z k
    v ^^^ (v >>> (256*2^k))

def signature := 0xf5d6a072ba6aeee7ccf4e7faa667615f15c830b41c2bfaa79f6c77f4dfeaa3fd

theorem checksum :
    foldColumn column 15%2^256=signature := by decide +kernel

theorem parityBit (z k q : Nat) :
    (foldColumn z k).testBit q=parity (fun i => z.testBit (q+256*i)) (2^k) := by
  induction k generalizing q with
  | zero => simp [foldColumn,parity]
  | succ k ih =>
    rw [foldColumn,Nat.testBit_xor,Nat.testBit_shiftRight,ih,ih,
      Nat.pow_succ,Nat.mul_two,RawCounter.parity_add]
    congr 1
    apply agree
    intro i _
    congr 1
    rw [Nat.mul_add];omega

theorem columnControl (n t : Nat) (l : t<2^24) : column.testBit t=sensed n t := by
  have p := Contact.region n true true t 1
  have q := Contact.region n true true t 2
  have h := (Contact.chart true true).1
  rw [Echo.evaluate h t 1 (by decide),Echo.sample,Nat.mod_eq_of_lt l] at p
  rw [Echo.evaluate h t 2 (by decide),Echo.sample,Nat.mod_eq_of_lt l] at q
  rw [column,Nat.testBit_or,sensed]
  exact (congrArg (fun v => v || _) p.symm).trans (congrArg (fun v => _ || v) q.symm)

theorem phases (n q : Nat) (h : q<256) : mixed 15 (table n q)=signature.testBit q := by
  have f : Contact.write+q=q+(board n).P*1087463 := by
    change Contact.write+q=q+256*1087463
    unfold Contact.write
    omega
  rw [table,f,shifted,localParity,←checksum,Nat.testBit_mod_two_pow,decide_eq_true h,
    Bool.true_and,parityBit]
  apply agree
  intro m l
  rw [control,state,literal,literal,columnControl _ _ (by omega)]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Parity
