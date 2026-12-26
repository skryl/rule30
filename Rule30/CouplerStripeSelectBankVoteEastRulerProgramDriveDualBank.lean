import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveDualCommand

/-! The controller and two-bit operand execute together for
every round on one unmodified orbit. The chosen input never
contains the future instruction stream. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Dual
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

attribute [local irreducible] cell

variable {x : Row} {o : Int} {t : Nat} {r : Store} {e f g : Bool}

def Loaded (x : Row) (o : Int) (t : Nat) (r : Store) (e f g : Bool) :=
  Suffix x t (o-3) (pack r e f g)

theorem Loaded.upper (h : Loaded x o t r e f g) :
    Suffix x t o (encode r) := by
  intro i
  rw [←(cells r e f g).1,Nat.testBit_shiftRight]
  rw [show o+↑i=o-3+↑(3+i:Nat) by omega]
  exact h _

theorem Loaded.lower (h : Loaded x o t r e f g) :
    cell x t (o-1)=e ∧ cell x t (o-2)=f ∧ cell x t (o-3)=g := by
  obtain ⟨_,l,v,w⟩ := cells r e f g
  rw [show o-1=o-3+↑(2:Nat) by omega,show o-2=o-3+↑(1:Nat) by omega]
  refine ⟨(h 2).trans l,(h 1).trans v,?_⟩
  simpa using (h 0).trans w

theorem Loaded.after (h : Loaded x o t r e f g) :
    let p := command r e
    let y := p.act f g
    Loaded x o (t+128) (next r) (e ^^ p.u) y.1 y.2 := by
  have s := Suffix.after h 128
  rw [action] at s
  exact s

def Running (x : Row) (o : Int) (r : Store) (e f g : Bool) (m : Nat) :=
  let z := controller r e m
  let y := bank r e f g m
  Loaded x o (128*m) z.1 z.2 y.1 y.2

theorem every (h : Loaded x o 0 r e f g) (m : Nat) :
    Running x o r e f g m := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Running,Nat.mul_succ,controller,bank]
    exact Loaded.after ih

structure Execute (x : Row) (o : Int) (t : Nat) (r : Store) (e f g : Bool) : Prop where
  physical : Round x o t r
  input : cell x t (o-1)=e ∧ cell x t (o-2)=f ∧ cell x t (o-3)=g
  result : let p := command r e
    cell x (t+128) (o-1)=(e ^^ p.u) ∧
    cell x (t+128) (o-2)=(f ^^ p.v) ∧
    cell x (t+128) (o-3)=(g ^^ (p.w && f) ^^ p.z)
  signal : cell x (t+52) (o-1)=
    (cell x (t+51) (o-1) ^^ (r.d || !gate r))

theorem execute (h : Loaded x o t r e f g) : Execute x o t r e f g := by
  have u := round h.upper
  refine ⟨u,h.lower,Loaded.lower h.after,?_⟩
  rw [show t+52=t+51+1 by omega,update,Int.sub_add_cancel,show o-1+2=o+1 by omega,
    u.fixed.1,u.fixed.2]
  simp only [next]
  exact (show ∀a b c : Bool,(a ^^ ((b ^^ (!c)) || !c))=(a ^^ (b || !c))
    by decide) _ _ _

def setup (y : Row) (o : Int) (r : Store) (e f g : Bool) :=
  install y (o-3) (pack r e f g)

theorem outside (y : Row) (o : Int) (r : Store) (e f g : Bool) :
    let x := setup y o r e f g
    (∀i : Int,i<o-3 → x i=y i) ∧ (∀i : Int,o+25<i → x i=false) := by
  have h : Loaded (setup y o r e f g) o 0 r e f g := load y _ _
  constructor
  · intro i l
    exact if_pos l
  intro i l
  have z := h.upper (i-o).toNat
  rw [show o+↑(i-o).toNat=i by omega,cell,Rule30.run,Int.natCast_zero,Int.add_zero] at z
  exact z.trans (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (layout r).1
    (Nat.pow_le_pow_right (by decide) (by omega))))

theorem unbounded (y : Row) (o : Int) (r : Store) (e f g : Bool) (m : Nat) :
    let z := controller r e m
    let v := bank r e f g m
    Execute (setup y o r e f g) o (128*m) z.1 z.2 v.1 v.2 :=
  execute (every (show Loaded (setup y o r e f g) o 0 r e f g from load y _ _) m)

/-- The selector is independent of both operand bits. -/
theorem programmable (p : Command) : ∃ r e,command r e=p ∧
    ∀y o f g,let x := setup y o r e f g
      cell x 128 (o-1)=(e ^^ p.u) ∧
      cell x 128 (o-2)=(f ^^ p.v) ∧
      cell x 128 (o-3)=(g ^^ (p.w && f) ^^ p.z) := by
  refine ⟨_,_,complete p,?_⟩
  intro y o f g
  have z := (unbounded y o (loadCommand p).1 (loadCommand p).2 f g 0).result
  simpa only [controller,bank,complete,Nat.mul_zero,Nat.zero_add] using z

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Dual
