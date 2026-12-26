import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveOctetCode

/-! Each successive opcode writes the same two physical rays.
The updated first bit enters the second, then the pair gates
another actual cell of the orbit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Octet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

attribute [local irreducible] cell

theorem add (u s t : Nat) : walk u (s+t)=walk (walk u s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [←Nat.add_assoc,walk,ih,walk]

theorem consume {p u n k : Nat} (h : test p u n=true) (l : k<n) :
    works (p.testBit k) (walk u (6*k)) := by
  induction n generalizing p u k with
  | zero => omega
  | succ n ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      have r := ih h.2 (Nat.lt_of_succ_lt_succ l)
      rw [Nat.testBit_shiftRight,Nat.add_comm 1 k,←add,Nat.add_comm 6,←Nat.mul_succ] at r
      exact r

def act (b f g : Bool) := (f ^^ b,g ^^ (f ^^ b))

def registers (p : Nat) (f g : Bool) : Nat → Bool × Bool
  | 0 => (f,g)
  | i+1 =>
    let q := registers p f g i
    act (p.testBit i) q.1 q.2

theorem order (f g : Bool) :
    (registers 1 f g 2).1=(registers 2 f g 2).1 ∧
    (registers 1 f g 2).2=(!(registers 2 f g 2).2) := by
  decide +revert +kernel

variable {x : Row} {o : Int} {p u i : Nat} {f g : Bool}

theorem exactWord (z : test p u 8=true) (h : Suffix x 0 o (pack u f g)) (l : i≤8) :
    let r := registers p f g i
    Suffix x (6*i) o (pack (walk u (6*i)) r.1 r.2) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have v := Suffix.after (ih (by omega)) 6
    rw [consume z (show i<8 by omega) _ _,←add,←Nat.mul_succ] at v
    exact v

theorem pins (v : Nat) (a b : Bool) :
    (pack v a b).testBit 0=b ∧ (pack v a b).testBit 1=a := by
  cases a <;> cases b <;> simp [pack,Nat.testBit] <;> omega

theorem read (z : test p u 8=true) (h : Suffix x 0 o (pack u f g)) (l : i≤8) :
    let r := registers p f g i
    cell x (6*i) (o+1)=r.1 ∧ cell x (6*i) o=r.2 := by
  have a := exactWord z h l
  have b := a 0
  rw [Int.natCast_zero,Int.add_zero] at b
  exact ⟨(a 1).trans (pins _ _ _).2,b.trans (pins _ _ _).1⟩

def setup (y : Row) (o : Int) (p : Fin 256) (f g : Bool) :=
  install y o (pack (compile p.val) f g)

theorem sizeBound (y : Row) (o : Int) (p : Fin 256) (f g : Bool) :
    let x := setup y o p f g
    (∀j : Int,j<o → x j=y j) ∧ (∀j : Int,o+27<j → x j=false) := by
  have z : pack (compile p.val) f g<2^28 := by
    have := size p.val
    cases f <;> cases g <;> simp [pack] <;> omega
  constructor
  · intro i l
    exact if_pos l
  intro i l
  dsimp only [setup,install]
  rw [if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem execute (y : Row) (o : Int) (p : Fin 256) (f g : Bool) (i : Nat) (l : i≤8) :
    let x := setup y o p f g
    let r := registers p.val f g i
    cell x (6*i) (o+1)=r.1 ∧ cell x (6*i) o=r.2 :=
  read (checked p) (load y o (pack (compile p.val) f g)) l

theorem use (y : Row) (o : Int) (p : Fin 256) (f g : Bool) (i : Nat) (l : i<8) :
    let x := setup y o p f g
    let t := 6*(i+1)
    let a := cell x (6*i) (o+1) ^^ p.val.testBit i
    let b := cell x (6*i) o
    cell x t (o+1)=a ∧ cell x t o=(b ^^ a) ∧
      cell x (t+1) (o-1)=(cell x t (o-1) ^^ (b || a)) := by
  obtain ⟨d,e⟩ := execute y o p f g i (by omega)
  obtain ⟨q,r⟩ := execute y o p f g (i+1) l
  dsimp only
  rw [d,e,update,show o-1+2=o+1 by omega,Int.sub_add_cancel,q,r]
  simp only [registers,act]
  refine ⟨True.intro,True.intro,?_⟩
  exact (show ∀a b c : Bool,(a ^^ ((b ^^ c) || c))=(a ^^ (b || c)) by decide) _ _ _

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Octet
