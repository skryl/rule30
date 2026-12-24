import Rule30.BobbinLogicReturnCyclerTwinProductProgram

/-! Exact common packet width and a limitation of this compilation.
The tag program is shared across the branches, but the number of
installed calls still incurs an exponential storage cost. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail
open Calls.Tail
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem inventory (d : Digit) : (packet d).Perm (packet 0) := by
  apply List.perm_iff_count.mpr
  intro x
  decide +revert +kernel

theorem packetWidth (d : Digit) : (Trio.deploy (packet d)).length=2404 := by
  exact ((inventory d).flatMap_right Trio.piece).length_eq.trans
    (show (Trio.deploy (packet 0)).length=2404 from rfl)

theorem jointWidth (v : Tape) : (joint v).length=2404*v.length := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [joint,List.flatMap_cons,List.length_append,packetWidth,←joint,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem encodeLower (w : Tape) (n : Nat) (p : Digit) :
    w.length≤(Drift.encode n p w).length := by
  induction w generalizing p with
  | nil => exact Nat.zero_le _
  | cons d w ih =>
    simp only [Drift.encode,Drift.token,List.length_append,List.length_cons,List.length_nil]
    have := ih (d+3)
    omega

theorem singleLower (w : Tape) : w.length≤(Drift.single w).length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons d w ih =>
    rw [Drift.single,List.flatMap_cons,List.length_append,List.length_cons,←Drift.single]
    have h : 1≤(Drift.emit d).length := by exact (show ∀x : Digit, 1≤(Drift.emit x).length by decide) d
    omega

theorem depositLower (w : Tape) (n : Nat) : w.length≤(Drift.deposit n w).length := by
  match n with
  | 0 => exact Nat.le_refl _
  | 1 => exact singleLower _
  | k+2 =>
    rw [Drift.deposit,Drift.delay,Drift.frame,List.length_append,List.length_append]
    split
    · have := encodeLower w (2*(k/2)) 4
      omega
    have h := encodeLower (Drift.single w) (2*(k/2)) 4
    have := singleLower w
    omega

theorem scriptLower (v : Tape) : v.length≤(script v).length := by
  rw [script,Drift.convert,List.length_append,List.length_append]
  have := depositLower v path.length
  omega

theorem cost (d : Table) (v : Tape) :
    2404*v.length < (install d v).length := by
  have a := Nat.le_trans (scriptLower v) (encodeLower (script v) 7 4)
  have b := Nat.le_trans a (depositLower (slot (script v)) 91)
  have h := Nat.mul_le_mul_left 2404 b
  change 2404*v.length≤2404*(Drift.deposit 91 (slot (script v))).length at h
  rw [install,before,shared,List.length_append,List.length_append,List.length_append,jointWidth]
  have e : 0<Trio.left.length := Nat.succ_pos _
  omega

theorem budget (ds : List Table) (v : Tape) :
    2404^ds.length*v.length≤(program v ds).length := by
  induction ds with
  | nil => simp [program]
  | cons d ds ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2404,Nat.mul_assoc,program]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_of_lt (cost d _))

theorem noCycle (d : Table) (v : Tape) : install d v≠v := by
  intro e
  have h := cost d v
  rw [e] at h
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail
