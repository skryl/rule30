import Rule30.MotorProgram
import Rule30.MotorProgramPrefix

/-!
Three more independent cells control whether the programmed operation is
reached. They compute NAND at the first reset. With this bit high every
possible upper word is silent forever. A diagnostic changes that one cell
on the open path and also blocks all signals.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Control
open Signal (heard matchAt)

set_option exponentiation.threshold 1024

/-- The three-bit control is at sites 111, 112, 139. The upper word q
begins at site 259 and is completely free in the first stage. -/
def raw (r : Input) (q : Nat) :=
  0x4ba2da2a24 + r.val%4 + 2^28*(r.val/4) + 2^84*0x406 + 2^148*q

def upper (m : Mask) (j : Input) (u : Nat) :=
  program m + 2^14*j.val + 2^17 + 2^589*u

def row (r : Input) (q : Nat) := start 19 (raw r q)

theorem open_path (m : Mask) (j : Input) (u : Nat) :
    raw 7 (upper m j u)=input m j u := by
  unfold raw upper input constant
  change 0x4ba2da2a24 + 7%4 + 2^28*(7/4) + 2^84*0x406 + _ = _
  omega

private theorem low (r : Input) (q : Nat) :
    load (raw r q) % 2^210 = load (raw r 0) % 2^210 := by
  unfold raw load
  omega

private theorem cells : ∀ r : Input,
    (raw r 0).testBit 0 = r.val.testBit 0 ∧
    (raw r 0).testBit 1 = r.val.testBit 1 ∧
    (raw r 0).testBit 28 = r.val.testBit 2 ∧
    enabled (raw r 0)=true ∧
    (payload (raw r 0)).testBit 15=decide (r.val≠7) ∧
    decide (r.val≠7)=(!(r.val.testBit 0 && r.val.testBit 1 && r.val.testBit 2)) := by
  decide +kernel

private theorem first_enabled (r : Input) (q : Nat) : enabled (raw r q)=true := by
  have h : raw r q % 2^12 = raw r 0 % 2^12 := by unfold raw; omega
  rw [enabled_low h]
  exact (cells r).2.2.2.1

private theorem restored (r : Input) (q : Nat) :
    load (payload (raw r q)) % 2^186=load (payload (raw r 0)) % 2^186 := by
  rw [←(reload _).mpr (first_enabled r q),←(reload _).mpr (first_enabled r 0)]
  exact advance_congr (advance_congr (low r q))

theorem encoding (r : Input) (q : Nat) :
    row r q 111=r.val.testBit 0 ∧ row r q 112=r.val.testBit 1 ∧
    row r q 139=r.val.testBit 2 ∧ ∀ i : Nat, row r q (259+↑i)=q.testBit i := by
  have h : raw r q % 2^148 = raw r 0 % 2^148 := by unfold raw; omega
  have e : raw r q >>> 148=q := by
    rw [Nat.shiftRight_eq_div_pow]
    unfold raw
    omega
  refine ⟨(literal 19 (raw r q) 0).trans
      ((mod_bits h (by decide)).trans (cells r).1),
    (literal 19 (raw r q) 1).trans
      ((mod_bits h (by decide)).trans (cells r).2.1),
    (literal 19 (raw r q) 28).trans
      ((mod_bits h (by decide)).trans (cells r).2.2.1),?_⟩
  intro i
  rw [row,show (259:Int)+↑i=19+92+↑(148+i:Nat) by omega,literal,
    ←Nat.testBit_shiftRight,e]

/-- The gate is physically readable at the first complete reset. -/
theorem gate (r : Input) (q : Nat) :
    run (row r q) 22=start 21 (payload (raw r q)) ∧
    run (row r q) 22 128=decide (r.val≠7) ∧
    run (row r q) 22 128=(!(row r q 111 && row r q 112 && row r q 139)) := by
  have e := mod_bits (restored r q) (show 62+15<186 by decide)
  rw [load_high,load_high] at e
  have a := cycle 19 (first_enabled r q)
  have b : run (row r q) 22 128=decide (r.val≠7) := by
    rw [row,a,show (128:Int)=19+2+92+↑(15:Nat) by decide,literal,e]
    exact (cells r).2.2.2.2.1
  obtain ⟨c,d,f,_⟩ := encoding r q
  refine ⟨a,b,?_⟩
  rw [b,c,d,f]
  exact (cells r).2.2.2.2.2

/-- Exact number of resets in closed cases, a lower bound when open. -/
def count (r : Input) := [10,5,3,4,7,6,3,12][r.val]'r.isLt

private def passes (r : Input) := [31,21,17,19,25,24,17,0][r.val]'r.isLt

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem checked : ∀ r : Input, let w := load (raw r 0)
    Prefix.returns (decide (r.val≠7)) 210 w (count r)=true ∧
    (r.val≠7 → count r<11 ∧ Prefix.escapes 210 w (passes r)=true) ∧
    (r.val=7 → count r=12) := by
  decide +kernel

theorem resets (r : Input) (q : Nat) :
    runs (raw r q) (count r) ∧ (r.val≠7 → enabled (state (raw r q) (count r))=false) := by
  obtain ⟨a,b⟩ := Prefix.counted (low r q) (checked r).1
  exact ⟨a,fun h => b (decide_eq_true h)⟩

/-- No assumption on the program or the operand, even in the open case. -/
theorem branch (r : Input) (q : Nat) :
    runs (raw r q) 11 ↔ run (row r q) 22 128=false := by
  rw [(gate r q).2.1]
  rw [decide_eq_false_iff_not]
  constructor
  · intro continuing stop
    have e := continuing _ (((checked r).2.1 stop).1)
    rw [(resets r q).2 stop] at e
    contradiction
  intro h i hi
  exact (resets r q).1 i (by rw [(checked r).2.2 (by omega)]; omega)

/-- Every one of the seven closed branches fails at a specific reset
attempt and escapes permanently, even for malformed upper words. -/
theorem closed (r : Input) (q : Nat) (h : r.val≠7) :
    (¬∃ y, run (row r q) (22*(count r+1))=start (19+2*↑(count r)+2) y) ∧
    ¬heard (row r q) := by
  obtain ⟨ok,stop⟩ := resets r q
  constructor
  · rw [Nat.mul_succ,row,run_add,(orbit (j:=19) (by decide) ok).1,cycle_iff,stop h]
    decide
  intro hit
  exact Prefix.silent (low r q) (((checked r).2.1 h).2)
    ((Signal.exactSignal (prepared 19 _) (by decide)).mp hit)

/-- Combining the two stages. The program is consulted only on the
open path, and all failures are silent for all time. -/
theorem autonomous (r : Input) (m : Mask) (j : Input) (u : Nat) :
    heard (row r (upper m j u)) ↔ r.val=7 ∧ m.val.testBit j.val=true := by
  by_cases h : r.val=7
  · rw [show r=7 from Fin.ext h,row,open_path,←launch,Program.autonomous]
    simp [show (7 : Input).val=7 by rfl]
  exact iff_of_false (closed r _ h).2 (fun event => h event.1)

theorem first (r : Input) (m : Mask) (j : Input) (u : Nat) :
    let x := row r (upper m j u)
    (matchAt x 836 ↔ r.val=7 ∧ answer m j=true) ∧ ∀ t<836, ¬matchAt x t := by
  dsimp only
  by_cases h : r.val=7
  · rw [show r=7 from Fin.ext h,row,open_path,←launch]
    simpa [show (7 : Input).val=7 by rfl] using Program.first m j u
  have never (t : Nat) : ¬matchAt (row r (upper m j u)) t :=
    fun event => (closed r _ h).2 ⟨t,event⟩
  exact ⟨iff_of_false (never _) (fun event => h event.1),fun t _ => never t⟩

/-- A six-input family with a NAND guard and a separately compiled
three-input function. The first stage produces an actual cell. -/
theorem programmable (f : Input → Bool) :
    let m := truthMask f
    program m < 2^13 ∧ ∀ (r j : Input) (u : Nat),
      let x := row r (upper m j u)
      run x 22 128=(!(x 111 && x 112 && x 139)) ∧
      (heard x ↔ run x 22 128=false ∧ f j=true) := by
  dsimp only
  refine ⟨program_lt _,?_⟩
  intro r j u
  refine ⟨(gate _ _).2.2,?_⟩
  rw [autonomous,(gate _ _).2.1]
  simp [truthMask,Plan.Packed.pack_bit,j.isLt]

/-- An intervention at the first reset, restricted to the computed NAND.
No other site is changed. -/
def changed (q : Nat) := flipAt true 128 (run (row 7 q) 22)

private def edited (q : Nat) := change true 15 (payload (raw 7 q))

private theorem flip (y : Nat) : change true 77 (load y)=load (change true 15 y) := by
  simp only [change,↓reduceIte]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<62
  · have e : load y%2^62=load (y ^^^ 2^15)%2^62 := by unfold load;omega
    rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (show ¬77=i by omega),
        Bool.xor_false,mod_bits e hi]
  obtain ⟨r,rfl⟩ : ∃ r, i=62+r := ⟨i-62,by omega⟩
  rw [Nat.testBit_xor,Nat.testBit_two_pow,load_high,load_high,Nat.testBit_xor,Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.mpr (by omega)

private theorem altered (q : Nat) : changed q=start 21 (edited q) := by
  rw [changed,(gate _ _).1,start,show (128:Int)=21+30+↑(77:Nat) by decide,flipped,flip]
  rfl

private theorem checkEdit : Prefix.returns true 186 (load (edited 0)) 3=true ∧
    Prefix.escapes 186 (load (edited 0)) 18=true := by
  decide +kernel

/-- Three further complete restorations after the intervention. The
next restoration fails, and the alarm remains silent forever. -/
theorem blocked (q : Nat) :
    (∃ y, run (changed q) 66=start 27 y) ∧
    (¬∃ y, run (changed q) 88=start 29 y) ∧ ¬heard (changed q) := by
  have e : load (edited q)%2^186=load (edited 0)%2^186 := by
    unfold edited
    rw [←flip,←flip]
    exact mod_change (restored 7 q) true 77
  obtain ⟨ok,stop⟩ := Prefix.counted e checkEdit.1
  have complete : run (changed q) 66=start 27 (state (edited q) 3) := by
    rw [altered]
    exact (orbit (j:=21) (by decide) ok).1
  refine ⟨⟨_,complete⟩,?_,?_⟩
  · rw [show (88:Nat)=66+22 by decide,run_add,complete,show (29:Int)=27+2 by decide,
      cycle_iff,stop rfl]
    decide
  rw [altered]
  intro hit
  exact Prefix.silent e checkEdit.2 ((Signal.exactSignal (prepared 21 _) (by decide)).mp hit)

def diagnostic (q t : Nat) :=
  if t<22 then run (row 7 q) t 0 else run (changed q) (t-22) 0

/-- Includes signal windows straddling the edit, for any upper word. -/
theorem suppressed (q t : Nat) :
    let s := diagnostic q
    ¬(s t=true ∧ s (t+1)=false ∧ s (t+11)=false) := by
  have early (k : Nat) (le : k≤32) :
      diagnostic q k=run (row 7 q) k 0 := by
    rw [diagnostic]
    split
    · rfl
    rename_i h
    conv => rhs; rw [show k=22+(k-22) by omega,run_add]
    apply light_cone
    intro p _ hp
    rw [changed,flipAt,decide_eq_false (show ¬p=128 by omega),Bool.and_false,Bool.xor_false]
  dsimp only
  intro hit
  by_cases lt : t<22
  · rw [early t (by omega),early (t+1) (by omega),early (t+11) (by omega)] at hit
    have ok : runs (raw 7 q) 1 := by
      intro i hi
      rw [show i=0 by omega]
      exact first_enabled _ _
    have bound := Signal.afterDecision (prepared 19 _) (by decide) (schedule ok).2 hit
    omega
  have late (k : Nat) (le : 22≤k) :
      diagnostic q k=run (changed q) (k-22) 0 := if_neg (by omega)
  rw [late t (by omega),late (t+1) (by omega),late (t+11) (by omega),
    show t+1-22=t-22+1 by omega,show t+11-22=t-22+11 by omega] at hit
  exact (blocked q).2.2 ⟨t-22,hit⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Control
