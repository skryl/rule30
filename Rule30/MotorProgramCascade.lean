import Rule30.MotorProgramCascadeSignal

/-!
Compile any binary function. Its output directly controls a cell storing
the conjunction with a separately encoded third bit. A one-site edit of
the first result changes both the downstream value and the stationary
alarm exactly when the third bit is set.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Cascade
open Signal (heard matchAt)

set_option exponentiation.threshold 1024

variable (m : Table) (j : Pair) (c : Bool) (u : Nat)

private theorem natural (t : Nat) : sample m j c u false t=run (launch m j c u) t 0 := by
  rw [sample]
  split
  · rfl
  rename_i h
  rw [checkpoint,unchanged,←run_add,Nat.add_sub_of_le (by omega)]

private theorem natural_event (t : Nat) :
    event m j c u false t ↔ matchAt (launch m j c u) t := by
  simp only [event,matchAt,natural]

/-- Uninterrupted computation and the exact time of the first alarm. -/
theorem autonomous :
    let x := launch m j c u
    let f := m.val.testBit j.val
    run x 385 155=f ∧ run x 396 148=f ∧ run x 396 164=(f && c) ∧
    run x 396 173=(!c) ∧
    (matchAt x 836 ↔ (f && c)=true) ∧ (∀ t<836, ¬matchAt x t) ∧
    (heard x ↔ (f && c)=true) := by
  have h := record m j c u false
  simp only [checkpoint,unchanged,←run_add,value,result,Bool.xor_false] at h
  have signal := alarm m j c u false
  simp only [natural_event, result,value,Bool.xor_false] at signal
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,signal⟩

def truthMask (f : Pair → Bool) : Table :=
  ⟨Plan.Packed.pack (fun i => if h : i<4 then f ⟨i,h⟩ else false) 4,
    Plan.Packed.pack_lt _ _⟩

/-- A program depends only on f. The flipped and unflipped cases have
identical launches and differ at most at the indicated site at tick 385. -/
theorem programmable (f : Pair → Bool) :
    let m := truthMask f
    ∀ (j : Pair) (c : Bool) (u : Nat) (e : Bool),
      let x := launch m j c u
      let y := flipAt e 155 (run x 385)
      let r := f j ^^ e
      run x 385 155=f j ∧ run y 11 148=r ∧ run y 11 164=(r && c) ∧
      run y 11 173=(!c) ∧ ((∃ t, event m j c u e t) ↔ (r && c)=true) := by
  dsimp only
  intro j c u e
  have eq : (truthMask f).val.testBit j.val=f j := by
    simp [truthMask,Plan.Packed.pack_bit,j.isLt]
  have h := record (truthMask f) j c u e
  have a := (alarm (truthMask f) j c u e).2.2
  simp only [result,value,eq] at h a
  exact ⟨(autonomous _ _ _ _).1.trans eq,h.2.1,h.2.2.1,h.2.2.2,a⟩

/-- Connect the earlier three-bit NAND to the two later operations. -/
def guarded (r : Input) :=
  Control.row r (field m j c + 2^589*u)

/-- All six operand cells are on the same initial row. The gate at tick
22 decides whether the programmed binary operation can be reached. -/
theorem guarded_alarm (r : Input) :
    let x := guarded m j c u r
    run x 22 128=(!(x 111 && x 112 && x 139)) ∧
    (heard x ↔ run x 22 128=false ∧ (m.val.testBit j.val && c)=true) := by
  dsimp only
  refine ⟨(Control.gate _ _).2.2,?_⟩
  rw [guarded,(Control.gate _ _).2.1]
  by_cases h : r.val=7
  · have same : Control.raw 7 (field m j c + 2^589*u)=input m j c u := by
      unfold Control.raw input constant
      change 0x4ba2da2a24 + 7%4 + 2^28*(7/4) + 2^84*0x406 + _ = _
      omega
    rw [show r=7 from Fin.ext h,Control.row,same,←launch,
      (autonomous m j c u).2.2.2.2.2.2]
    simp [show (7 : Input).val=7 by rfl]
  exact iff_of_false (Control.closed r _ h).2 (by simp [h])

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Cascade
