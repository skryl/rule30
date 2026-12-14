import Rule30.QuickLibraryPulseLoopData

/-!
Three independent bits in ordinary memory supply a literal address
and two old operands. They require no duplicate wires. The selected
value is the control used by the next probe.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Loop
open Packet (evolve Has)
open Plan.Packed

def scanner : Script := fun _ => .probe

def layout (a l r : Bool) := 0x2a1 + 2^13*a.toNat + 2^14*l.toNat + 2^16*r.toNat
def literal (a l r : Bool) (rest : Nat) := join 1 23 (layout a l r) rest

private theorem narrow (x i t n : Nat) (hi : i+2*t<n) :
    (evolve x t).testBit i=(evolve (x%2^n) t).testBit i := by
  let p : Watched.Control.Rail := fun _ => false
  have a : Has (seed p x) 0 n (x%2^n) := by
    intro j hj
    rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
    exact (seed_data p x j).symm
  have b := a.after t (m:=i+1) (by omega) i (by omega)
  exact ((seed_data p x).after t i).symm.trans b.symm

theorem sense_low (w : Nat) : sense w=sense (w%2^23) := by
  rw [sense,narrow _ 50 12 (52+23) (by decide),Cmd.low]
  rfl

private theorem low (a l r : Bool) (rest : Nat) :
    literal a l r rest % 2^23=layout a l r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases h : i<23
  · rw [decide_eq_true h,Bool.true_and]
    simpa only [bit,literal,Nat.one_mul,Nat.add_zero] using
      (join_left (L:=1) (x:=layout a l r) (y:=rest) (j:=0) (by decide) h)
  rw [decide_eq_false h,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show layout a l r<2^23 by cases a <;> cases l <;> cases r <;> decide)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))).symm

theorem literal_high (a l r : Bool) (rest i : Nat) :
    (literal a l r rest).testBit (23+i)=rest.testBit i := by
  simpa [literal,bit,show 23+i-23=i by omega] using
    (join_right (L:=1) (x:=layout a l r) (y:=rest) (n:=23) (i:=23+i) (j:=0) (by omega))

variable {a l r b : Bool} {w : Nat}

theorem layout_reg (h : w%2^23=layout a l r) : Reg false w := by
  have e := congrArg (fun x : Nat => x%2^10) h
  change w%2^23%2^10=layout a l r%2^10 at e
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^10 ∣ 2^23)] at e
  change w%2^10=0x2a1
  rw [e]
  cases a <;> cases l <;> cases r <;> decide

theorem layout_raw (h : w%2^23=layout a l r) :
    w.testBit 13=a ∧ w.testBit 14=l ∧ w.testBit 16=r := by
  have bit (i : Nat) (hi : i<23) : w.testBit i=(layout a l r).testBit i := by
    rw [←h,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  rw [bit _ (by decide),bit 14 (by decide),bit 16 (by decide)]
  cases a <;> cases l <;> cases r <;> decide

theorem layout_select (h : w%2^23=layout a l r) :
    sense w=(if a then r else l) := by
  rw [sense_low,h]
  cases a <;> cases l <;> cases r <;> decide +kernel

theorem registered (a l r : Bool) (rest : Nat) : Reg false (literal a l r rest) :=
  layout_reg (low a l r rest)

theorem raw (a l r : Bool) (rest : Nat) :
    let x := start scanner (literal a l r rest)
    x 13=a ∧ x 14=l ∧ x 16=r := by
  exact layout_raw (low a l r rest)

theorem chosen (a l r : Bool) (rest : Nat) :
    let x := start scanner (literal a l r rest)
    let y := if a then r else l
    run x 12 10=y ∧ run x 26 2=y ∧ run x 39 2=(!y) ∧ run x 52 2=y ∧
    run x 78 2=(!y && run x 64 10) := by
  have e := staged scanner 0 (registered a l r rest)
  have d := e.probe
  have f := feedback scanner (registered a l r rest) 1 rfl
  rw [layout_select (low a l r rest)] at d
  have first := d.1
  have out := d.2.1
  rw [first] at out
  change run (start scanner _) 26 2=(if a then r else l) at out
  have again := d.2.2.2.trans out
  simp only
  refine ⟨first,out,d.2.2.1.trans (congrArg Bool.not out),again,?_⟩
  rw [←again]
  exact f.1

theorem scanner_hit (h : Reg b w) (k : Nat) :
    alarm.fires (run (start scanner w) (52*(k+1))) ↔
      control scanner w k=false ∧ response (word scanner w k >>> 10)=true := by
  rw [(running scanner h (k+1)).report,control,word,show scanner k=.probe by rfl,(h.repeated scanner k).probed]
  simp [scanner]

theorem first_report (a l r : Bool) (rest : Nat) :
    let x := start scanner (literal a l r rest)
    (∀ t<52, ¬alarm.fires (run x t)) ∧
      (alarm.fires (run x 52) ↔ (if a then r else l)=true) := by
  have h := registered a l r rest
  constructor
  · intro t lt f
    obtain ⟨e,_,q⟩ := (exact_time scanner h t).mp f
    rw [show t/52=0 by omega,control,word,h.bit] at q
    contradiction
  have q := running scanner h 1
  have e := q.control.symm.trans (chosen a l r rest).2.2.2.1
  exact q.report.trans (by rw [e];simp [scanner])

end Rule30.Quick.Seven.Library.Pulse.Loop
