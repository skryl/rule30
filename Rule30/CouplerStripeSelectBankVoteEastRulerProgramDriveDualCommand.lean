import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveDual

/-! A separate two-bit operand with the full eight possible
triangular permutations. The controller also writes one of its
own bits. All sixteen joint choices are realized. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Dual
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- The first flag changes the controller. The last three
specify an action on a separate two-bit operand. -/
structure Command where
  u : Bool
  v : Bool
  w : Bool
  z : Bool
  deriving DecidableEq

def Command.act (p : Command) (f g : Bool) : Bool × Bool :=
  (f ^^ p.v,g ^^ (p.w && f) ^^ p.z)

def number (r : Store) (e : Bool) : Nat :=
  r.a.toNat+2*r.b.toNat+4*r.c.toNat+8*r.d.toNat+16*e.toNat

/-- Four truth tables of the physical state transition.
These constants are specifications and are never put on the row. -/
def command (r : Store) (e : Bool) : Command :=
  let i := number r e
  ⟨(0xab98ab98:Nat).testBit i,(0xf376a124:Nat).testBit i,
   (0xc4d5c4d5:Nat).testBit i,(0x321adce5:Nat).testBit i⟩

def loadCommand (p : Command) : Store × Bool :=
  let i := p.z.toNat+2*p.v.toNat+4*p.u.toNat+8*p.w.toNat
  let k := (0x7fce414810ca1632d581:Nat) >>> (5*i)
  (⟨k.testBit 0,k.testBit 1,k.testBit 2,k.testBit 3⟩,k.testBit 4)

theorem complete (p : Command) : command (loadCommand p).1 (loadCommand p).2=p := by
  cases p
  decide +revert +kernel

/-- Low bit g, next f, followed by the one-bit control e. -/
def pack (r : Store) (e f g : Bool) : Nat :=
  8*encode r+4*e.toNat+2*f.toNat+g.toNat

theorem cells (r : Store) (e f g : Bool) :
    let v := pack r e f g
    v >>> 3=encode r ∧ v.testBit 2=e ∧ v.testBit 1=f ∧ v.testBit 0=g := by
  cases r
  decide +revert +kernel

theorem action (r : Store) (e f g : Bool) :
    let p := command r e
    let fg := p.act f g
    walk (pack r e f g) 128=pack (next r) (e ^^ p.u) fg.1 fg.2 := by
  cases r
  decide +revert +kernel

def controller (r : Store) (e : Bool) : Nat → Store × Bool
  | 0 => (r,e)
  | m+1 =>
    let x := controller r e m
    (next x.1,x.2 ^^ (command x.1 x.2).u)

def issue (r : Store) (e : Bool) (m : Nat) :=
  let x := controller r e m
  command x.1 x.2

def bank (r : Store) (e f g : Bool) : Nat → Bool × Bool
  | 0 => (f,g)
  | m+1 =>
    let y := bank r e f g m
    (issue r e m).act y.1 y.2

/-- The controller returns after eight orders. The data need
not return. The next block acts on the changed bank. -/
theorem returns (r : Store) (e : Bool) : controller r e 8=(r,e) := by
  cases r
  decide +revert +kernel

theorem distinct (u v w z : Bool) (p : Command)
    (h : ∀f g,p.act f g=(Command.mk u v w z).act f g) :
    p.v=v ∧ p.w=w ∧ p.z=z := by
  have dv := congrArg Prod.fst (h false false)
  have dz := congrArg Prod.snd (h false false)
  have dw := congrArg Prod.snd (h true false)
  simp [Command.act] at dv dz dw
  refine ⟨dv,?_,dz⟩
  rw [dz] at dw
  exact (show ∀a b c : Bool,(a ^^ c)=(b ^^ c) → a=b by decide) _ _ _ dw

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Dual
