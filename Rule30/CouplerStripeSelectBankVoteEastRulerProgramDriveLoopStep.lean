import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveLoopCode

/-! Project the packed certificate to a single controller and
arbitrary independent input bits. Each sixteenth tick returns the
controller in the next phase. Phase four is already phase zero. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Loop
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Op where
  v : Bool
  w : Bool
  z : Bool
  deriving DecidableEq

def Op.act (p : Op) (f g : Bool) := (f ^^ p.v,g ^^ (f && p.w) ^^ p.z)

def get (h : Page) (i : Lane) (k : Nat) : Op :=
  ⟨bit h i (3*k),bit h i (3*k+1),bit h i (3*k+2)⟩

def seed (h : Page) (i : Lane) (k : Nat) (f g : Bool) :=
  slot i (head h k) ||| (2*f.toNat) ||| g.toNat

theorem wideBits (i : Lane) (f : Bool) :
    slot i (wide f)=f.toNat ∧ slot i (2*wide f)=2*f.toNat := by
  cases f
  · simp [wide]
  simp only [wide,if_true,Bool.toNat_true,Nat.mul_one]
  exact ⟨(masks i).1,(masks i).2.1⟩

theorem column (h : Page) (i : Lane) (k : Nat) :
    slot i (col h k)=(bit h i k).toNat ∧
    slot i (2*col h k)=2*(bit h i k).toNat := by
  by_cases l : k<8
  · simp only [col,bit,if_pos l]
    exact stripeBits i ⟨k,l⟩
  simp only [col,bit,if_neg l]
  exact wideBits ..

theorem step (h : Page) (i : Lane) (k : Fin 4) (f g : Bool) :
    let y := (get h i k.val).act f g
    walk (seed h i k.val f g) 16=seed h i (k.val+1) y.1 y.2 := by
  have e := checked h k f g
  simp only [trial,beq_iff_eq] at e
  have u := congrArg (slot i) e
  simp only [project,put,slot_or,slot_xor,slot_and,(wideBits i f).1,(wideBits i f).2,
    (wideBits i g).1,(column h i _).1,(column h i _).2] at u
  have v : ∀a b : Bool,(2*a.toNat ^^^ 2*b.toNat)=2*(a ^^ b).toNat := by decide
  have z : ∀a b c d : Bool,
      (a.toNat ^^^ (b.toNat &&& c.toNat) ^^^ d.toNat)=(a ^^ (b && c) ^^ d).toNat :=
    by decide
  rw [v,z] at u
  exact u

theorem pins (h : Page) (i : Lane) (k : Nat) (f g : Bool) :
    (seed h i k f g).testBit 1=f ∧ (seed h i k f g).testBit 0=g := by
  simp only [seed,head,slot_and,(masks i).2.2.2.2,Nat.testBit_or,Nat.testBit_and,
    show ((2^32-4):Nat).testBit 0=false by decide,
    show ((2^32-4):Nat).testBit 1=false by decide,Bool.and_false]
  cases f <;> cases g <;> decide

theorem size (h : Page) (i : Lane) (k : Nat) (f g : Bool) :
    seed h i k f g<2^32 := by
  have y := wideBits i f
  rw [seed,←y.2,←(wideBits i g).1,←slot_or,←slot_or]
  exact Nat.mod_lt _ (by decide)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Loop
