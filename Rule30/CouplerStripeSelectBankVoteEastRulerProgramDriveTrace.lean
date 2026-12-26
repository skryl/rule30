import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveCode

/-! Exact unbounded repetition on the unmodified Rule 30 orbit.
All sites strictly west of the instruction are still unrestricted. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- The coordinate o in this frame is the physical site o+t. -/
def cell (x : Row) (t : Nat) (o : Int) := Rule30.run x t (o+↑t)
attribute [local irreducible] cell

theorem update (x : Row) (t : Nat) (o : Int) :
    cell x (t+1) o=(cell x t o ^^ (cell x t (o+1) || cell x t (o+2))) := by
  unfold cell
  rw [Rule30.run,Rule30.step,Rule30.localRule,
    show o+↑(t+1:Nat)-1=o+↑t by omega,
    show o+↑(t+1:Nat)+1=o+2+↑t by omega,
    show o+↑(t+1:Nat)=o+1+↑t by omega]

def Suffix (x : Row) (t : Nat) (o : Int) (u : Nat) :=
  ∀i : Nat,cell x t (o+↑i)=u.testBit i

variable {x : Row} {t u : Nat} {o : Int} {op a b c : Bool}

theorem Suffix.one (h : Suffix x t o u) : Suffix x (t+1) o (hop u) := by
  intro i
  rw [update,hop,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,show o+↑i+1=o+↑(1+i:Nat) by omega,
    show o+↑i+2=o+↑(2+i:Nat) by omega,h,h,h]

theorem Suffix.after (h : Suffix x t o u) (v : Nat) :
    Suffix x (t+v) o (walk u v) := by
  induction v with
  | zero => exact h
  | succ v ih => rw [walk,←Nat.add_assoc];exact ih.one

theorem period (h : Suffix x t o (code op a b c)) :
    Suffix x (t+32) o (code op (!a) (b ^^ a) (write op a b c)) := by
  rw [←cycle]
  exact h.after 32

structure Register where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

def tick (op : Bool) (r : Register) : Register :=
  ⟨!r.a,r.b ^^ r.a,write op r.a r.b r.c⟩

def state (op : Bool) (r : Register) : Nat → Register
  | 0 => r
  | m+1 => tick op (state op r m)

def word (op : Bool) (r : Register) := code op r.a r.b r.c

theorem orbit {r : Register} (h : Suffix x t o (word op r)) (m : Nat) :
    Suffix x (t+32*m) o (word op (state op r m)) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [state,Nat.mul_succ,←Nat.add_assoc]
    exact period ih

theorem allStates (op a b c d e f : Bool) :
    ∃i : Fin 8,state op ⟨a,b,c⟩ i.val=⟨d,e,f⟩ := by
  have h : ¬∀i : Fin 8,state op ⟨a,b,c⟩ i.val≠⟨d,e,f⟩ := by decide +revert +kernel
  exact Classical.byContradiction (fun g => h (fun i e => g ⟨i,e⟩))

theorem returnEight (op a b c : Bool) :
    state op ⟨a,b,c⟩ 8=⟨a,b,c⟩ := by
  decide +revert +kernel

/-- Loading the eastern suffix leaves the whole western input free. -/
def install (y : Row) (o : Int) (u : Nat) : Row :=
  fun i => if i<o then y i else u.testBit (i-o).toNat

theorem load (y : Row) (o : Int) (u : Nat) : Suffix (install y o u) 0 o u := by
  intro i
  unfold cell
  rw [Rule30.run,Int.natCast_zero,Int.add_zero,install,if_neg (by omega),
    show (o+↑i-o).toNat=i by omega]

theorem bounds (y : Row) (o : Int) (op a b c : Bool) :
    let x := install y o (code op a b c)
    (∀i : Int,i<o → x i=y i) ∧ (∀i : Int,o+16<i → x i=false) := by
  constructor
  · intro i l
    exact if_pos l
  intro i l
  dsimp only [install]
  rw [if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pins op a b c).1
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive
