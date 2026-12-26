import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveByteCode

/-! On one ordinary Rule 30 orbit a fixed pair of data rays
executes a chosen cyclic byte, low bit first. Each symbol takes
sixteen ticks. A separate western cell uses the result one tick
later. The same 437-cell controller works for all operand pairs. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Byte
set_option Elab.async false
set_option maxHeartbeats 1900000
attribute [local irreducible] cell stock representative phase code

def select (p : Program) (k : Nat) := p.val.testBit (k%8)
def payload (p : Program) (k : Nat) := head (code p) (phase p+k)
def stateAt (p : Program) (k : Nat) := frame (code p) (phase p+k)
def setup (y : Row) (o : Int) (p : Program) (f g : Bool) :=
  install y o (stateAt p 0 f g)

def data (p : Program) (f g : Bool) : Nat → Bool × Bool
  | 0 => (f,g)
  | k+1 =>
    let d := data p f g k
    (action (select p k)).act d.1 d.2

theorem issued (p : Program) (k : Nat) :
    (code p).val.testBit ((phase p+k)%8)=select p k := by
  rw [show (phase p+k)%8=(phase p+k%8)%8 by omega]
  exact (choice p).2.2 ⟨k%8,by omega⟩

theorem next (p : Program) (k : Nat) (f g : Bool) :
    let u := (action (select p k)).act f g
    walk (stateAt p k f g) 16=stateAt p (k+1) u.1 u.2 := by
  have h := (verified (code p) (choice p).1 ⟨(phase p+k)%8,by omega⟩).2 f g
  simp only [test,beq_iff_eq,issued] at h
  simp only [stateAt,frame,head,Nat.mod_mod] at h ⊢
  rw [show ((phase p+k)%8+1)%8=(phase p+(k+1))%8 by omega] at h
  exact h

theorem pins (p : Program) (k : Nat) (f g : Bool) :
    (stateAt p k f g).testBit 1=f ∧ (stateAt p k f g).testBit 0=g ∧
    (∀i : Nat,(stateAt p k f g).testBit (i+2)=(payload p k).testBit i) := by
  have e : stateAt p k f g=payload p k*4+2*f.toNat+g.toNat := rfl
  rw [e,Nat.testBit_to_div_mod,Nat.testBit_to_div_mod]
  refine ⟨?_,?_,?_⟩
  · cases f <;> cases g <;> simp <;> omega
  · cases f <;> cases g <;> simp <;> omega
  intro i
  rw [Nat.testBit_add]
  congr 1
  cases f <;> cases g <;> simp <;> omega

theorem bound (p : Program) (k : Nat) (f g : Bool) :
    stateAt p k f g<2^439 := by
  have h := (verified (code p) (choice p).1 ⟨(phase p+k)%8,by omega⟩).1
  simp only [stateAt,frame,head,Nat.mod_mod] at h ⊢
  cases f <;> cases g <;> simp <;> omega

theorem finite (y : Row) (o : Int) (p : Program) (f g : Bool) :
    let x := setup y o p f g
    (∀i<o,x i=y i) ∧ (∀i≥o+439,x i=false) := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro i l
  dsimp only [setup,install]
  rw [if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound _ _ _ _)
    (Nat.pow_le_pow_right (by decide) (by omega)))

variable {x : Row} {o : Int} {p : Program} {f g : Bool}

theorem states (h : Suffix x 0 o (stateAt p 0 f g)) (k : Nat) :
    let d := data p f g k
    Suffix x (16*k) o (stateAt p k d.1 d.2) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have a := ih.after 16
    rw [next,←Nat.mul_succ] at a
    exact a

theorem physical (h : Suffix x 0 o (stateAt p 0 f g)) (k : Nat) :
    let d := data p f g k
    cell x (16*k) (o+1)=d.1 ∧ cell x (16*k) o=d.2 ∧
    ∀i : Nat,cell x (16*k) (o+↑(i+2:Nat))=(payload p k).testBit i := by
  have a := states h k
  let d := data p f g k
  have r := pins p k d.1 d.2
  have z := a 0
  rw [Int.natCast_zero,Int.add_zero] at z
  exact ⟨(a 1).trans r.1,z.trans r.2.1,fun i => (a (i+2)).trans (r.2.2 i)⟩

theorem returns (h : Suffix x 0 o (stateAt p 0 f g)) (k i : Nat) :
    cell x (128*k) (o+↑(i+2:Nat))=cell x 0 (o+↑(i+2:Nat)) := by
  rw [show 128*k=16*(8*k) by omega,(physical h (8*k)).2.2 i,
    show 0=16*0 from rfl,(physical h 0).2.2 i]
  simp only [payload,head,show (phase p+8*k)%8=(phase p+0)%8 by omega]

theorem execute (y : Row) (o : Int) (p : Program) (f g : Bool) (k : Nat) :
    let x := setup y o p f g
    let t := 16*k
    let d := data p f g k
    let u := (action (select p k)).act (cell x t (o+1)) (cell x t o)
    cell x t (o+1)=d.1 ∧ cell x t o=d.2 ∧
    cell x (t+16) (o+1)=u.1 ∧ cell x (t+16) o=u.2 ∧
    cell x (t+17) (o-1)=(cell x (t+16) (o-1) ^^ (u.2 || u.1)) ∧
    ∀i : Nat,cell x (128*k) (o+↑(i+2:Nat))=cell x 0 (o+↑(i+2:Nat)) := by
  let x := setup y o p f g
  have h : Suffix x 0 o (stateAt p 0 f g) := load _ _ _
  have b := physical h k
  refine ⟨b.1,b.2.1,?_,?_,?_,returns h k⟩
  · rw [b.1,b.2.1]
    simpa only [Nat.mul_succ,data] using (physical h (k+1)).1
  · rw [b.1,b.2.1]
    simpa only [Nat.mul_succ,data] using (physical h (k+1)).2.1
  rw [b.1,b.2.1,show 16*k+17=16*k+16+1 by omega,update,Int.sub_add_cancel,
    show o-1+2=o+1 by omega]
  have z := physical h (k+1)
  simp only [Nat.mul_succ,data] at z
  rw [z.1,z.2.1]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Byte
