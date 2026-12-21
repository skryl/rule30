import Rule30.BobbinLogicReturnCyclerTwinStreamTree

/-! Counting only live copies does not account for the static texts.
Even before the five-bit slot encoding, each extra level of this
specific compiler multiplies their minimum size by at least 90. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem singleBound (w : Tape) : w.length≤(Drift.single w).length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons r w ih =>
    rw [Drift.single,List.flatMap_cons,List.length_append,←Drift.single,List.length_cons]
    have e : 1≤(Drift.emit r).length := by decide +revert
    omega

theorem encodeBound (n : Nat) (p : Digit) (w : Tape) :
    w.length≤(Drift.encode n p w).length := by
  induction w generalizing p with
  | nil => exact Nat.zero_le _
  | cons r w ih =>
    rw [Drift.encode,Drift.token,List.length_append,List.length_append,List.length_cons,
      show ([Drift.bead n]:Tape).length=1 by rfl]
    have h := ih (r+3)
    omega

theorem depositBound (n : Nat) (w : Tape) :
    w.length≤(Drift.deposit n w).length := by
  match n with
  | 0 => exact Nat.le_refl _
  | 1 => exact singleBound _
  | k+2 =>
    rw [Drift.deposit,Drift.delay,Drift.frame,List.length_append,List.length_append]
    have a := encodeBound (2*(k/2)) 4 w
    have b := encodeBound (2*(k/2)) 4 (Drift.single w)
    have d := singleBound w
    split <;> omega

theorem steerBound (p q : Digit) (w : Tape) :
    w.length≤(Fifo.steer p q w).length := by
  induction w generalizing p with
  | nil => exact Nat.zero_le _
  | cons r w ih =>
    rw [Fifo.steer,List.length_append,List.length_cons,List.length_cons]
    have i := ih (r+4)
    omega

theorem raisedBound (a b : Tape) (w : Tape) : w.length≤(raise a b w).length := by
  induction a generalizing b with
  | nil => cases b <;> exact Nat.le_refl _
  | cons p a ih =>
    cases b with
    | nil => exact Nat.le_refl _
    | cons q b =>
      rw [raise,Exact.key,Fifo.middle,List.length_map]
      exact Nat.le_trans (ih b) (steerBound _ _ _)

def rate (b : Bool) := if b then 46 else 44

theorem packetBound (b : Bool) (r : Digit) : rate b ≤ (packet b r).length := by
  cases b <;> decide +revert +kernel

theorem halfBound (b : Bool) (w : Tape) :
    rate b * w.length≤(w.flatMap (packet b)).length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons r w ih =>
    rw [List.length_cons,Nat.mul_succ,List.flatMap_cons,List.length_append]
    have i := packetBound b r
    omega

theorem panelBound (f : Bool → Tape) :
    44*(f false).length+46*(f true).length≤(panel f).length := by
  apply Nat.le_trans _ (raisedBound _ _ _)
  rw [pair,List.length_append]
  exact Nat.add_le_add (halfBound false _) (halfBound true _)

def ink : Template → Nat
  | .text u => u.length
  | .copy => 0
  | .append a b => ink a+ink b

theorem mixBound {a b : Template} (h : Same a b) :
    44*ink a+46*ink b≤ink (template (mix a b)) := by
  induction h with
  | text x y =>
    exact Nat.le_trans (panelBound (fun b => if b then y else x)) (depositBound _ _)
  | copy =>
    change 0 ≤ _
    exact Nat.zero_le _
  | append _ _ i j =>
    rw [ink,ink,mix,template,ink]
    omega

theorem testBound (a : Digit) : 1≤ink (template (trigger a)) := by
  have h : 1≤(slot a).length := by decide +revert
  have k := depositBound 63 (slot a)
  change 1≤(_+((_+(Drift.deposit 63 (slot a)).length)+_))+_
  omega

theorem branchBound {a b : Template} (h : Same a b) (p : Digit) :
    44*ink a+46*ink b+1≤ink (branch p a b) := by
  have i := mixBound h
  have j := testBound p
  change _≤(_+(ink (template (mix a b))+ink (template (trigger p))))+_
  omega

theorem cost {n : Nat} (t : Tree (n+1)) : 90^n≤ink (compile t) := by
  induction n with
  | zero =>
    cases t with
    | ask a l r =>
      rw [compile,Nat.pow_zero]
      have i := branchBound (shape l r) a
      omega
  | succ n ih =>
    cases t with
    | ask a l r =>
      rw [compile,Nat.pow_succ]
      have i := branchBound (shape l r) a
      have j := ih l
      have k := ih r
      omega

theorem bufferBound (w : Word) (u : Tape) (n : Nat) :
    5*u.length≤(buffer u n w).length := by
  induction w generalizing n with
  | nil =>
    rw [buffer,Energy.size]
    have h := depositBound n u
    omega
  | cons b w ih =>
    rw [buffer,List.length_append,List.length_append]
    have i := ih (n+5)
    omega

theorem rawBound (t : Template) (v w : Word) :
    5*(slots t*v.length+ink t)≤(raw v w t).length := by
  induction t with
  | text u =>
    rw [slots,Nat.zero_mul,Nat.zero_add]
    exact bufferBound _ _ _
  | copy =>
    rw [slots,Nat.one_mul,ink,Nat.add_zero,raw,Energy.size,bank,List.length_map]
    exact Nat.le_refl _
  | append _ _ i j =>
    rw [slots,Nat.add_mul,ink,raw,List.length_append]
    omega

theorem budget {n : Nat} (t : Tree (n+1)) (v w : Word) :
    5*((1+5*(n+1))*v.length+90^n)≤(input t v w).length := by
  have h := rawBound (compile t) v w
  rw [inventory] at h
  have i := cost t
  rw [input,build,List.length_append]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
