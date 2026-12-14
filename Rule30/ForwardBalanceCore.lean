import Rule30.ForwardCarry

/-!
For every fixed driving prefix, every even number of forward ticks
acts by an affine unitriangular permutation on the next three bits.
The cancellation of the quadratic term already happens in two ticks.
-/
namespace Rule30.ForwardBalance
open RingScan ForwardReach
open ForwardWall (Through)

structure Triple where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq, Repr

def take (v : Cells) : Triple := ⟨v.a,v.b,v.c⟩

def Triple.withLast (v : Triple) (u : Bool) : Cells := ⟨v.a,v.b,v.c,u⟩

def read (x : Tape) (d : Nat) := take (cells x d)

def Triple.tick (v : Triple) (d e : Bool) : Triple :=
  ⟨v.a ^^ (d || e),v.b ^^ (v.a || d),v.c ^^ (v.a || v.b)⟩

structure Affine where
  x : Bool
  y : Bool
  z : Bool
  p : Bool
  q : Bool
  r : Bool
  deriving DecidableEq, Repr

def Affine.apply (u : Affine) (v : Triple) : Triple :=
  ⟨v.a ^^ u.x, v.b ^^ u.y ^^ (u.p && v.a),
   v.c ^^ u.z ^^ (u.q && v.a) ^^ (u.r && v.b)⟩

def Affine.same : Affine := ⟨false,false,false,false,false,false⟩

def Affine.thenDo (u v : Affine) : Affine :=
  ⟨u.x ^^ v.x, u.y ^^ v.y ^^ (v.p && u.x),
   u.z ^^ v.z ^^ (v.q && u.x) ^^ (v.r && u.y),
   u.p ^^ v.p, u.q ^^ v.q ^^ (v.r && u.p), u.r ^^ v.r⟩

def Affine.two (d e f g : Bool) : Affine :=
  let h := d || e
  ⟨h ^^ (f || g),d ^^ (h || f),h,d ^^ f,h,h⟩

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

theorem Affine.comp (u v : Affine) (w : Triple) :
    (u.thenDo v).apply w=v.apply (u.apply w) := by
  simp only [thenDo,apply,Bool.and_xor_distrib_left,Bool.and_xor_distrib_right]
  congr 1 <;> ac_rfl

theorem Affine.second (w : Triple) (d e f g : Bool) :
    (two d e f g).apply w=(w.tick d e).tick f g := by
  rcases w with ⟨a,b,c⟩
  cases d <;> cases e <;> cases f <;> cases g <;> cases a <;> cases b <;> cases c <;>
    decide +kernel

def pair (x : Tape) (d : Nat) : Affine :=
  Affine.two (x d) (x (d-1)) (push x d) (push x (d-1))

/-- Compose a finite number of two-tick maps. -/
def action (x : Tape) (d : Nat) : Nat → Affine
  | 0 => .same
  | n+1 => (action x d n).thenDo (pair (steps x (2*n)) d)

variable {x z : Tape} {d : Nat}

theorem tick (x : Tape) (hd : 0<d) :
    read (push x) d=(read x d).tick (x d) (x (d-1)) := by
  cases d with
  | zero => omega
  | succ d =>
    simp only [read,take,cells,push,Triple.tick]
    rw [Bool.or_comm (x (d+1+2)),Nat.add_sub_cancel]

theorem acted (hd : 0<d) (s : Through z x d) (n : Nat) :
    read (steps z (2*n)) d=(action x d n).apply (read z d) := by
  induction n with
  | zero =>
    simp [Nat.mul_zero,steps,action,Affine.same,Affine.apply]
  | succ n ih =>
    have h := s.time (2*n)
    have b := s.time (2*n+1)
    rw [Nat.mul_succ,steps,steps,tick _ hd,tick _ hd,ih,
      h d (by omega),h (d-1) (by omega)]
    rw [steps,steps] at b
    rw [b d (by omega),b (d-1) (by omega),action,Affine.comp,pair,Affine.second]

/-- The four remaining coefficients when A inverts and B has no A term. -/
structure Mode where
  flip : Bool
  carry : Bool
  control : Bool
  offset : Bool
  deriving DecidableEq, Repr

def Mode.index (m : Mode) : Fin 16 :=
  ⟨m.flip.toNat+2*m.carry.toNat+4*m.control.toNat+8*m.offset.toNat,by
    rcases m with ⟨a,b,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

def mode (j : Fin 16) : Mode :=
  ⟨j.val.testBit 0,j.val.testBit 1,j.val.testBit 2,j.val.testBit 3⟩

theorem Mode.decode (m : Mode) : mode m.index=m := by
  rcases m with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def Affine.mode (u : Affine) : Mode := ⟨u.y,u.q,u.r,u.z⟩

def Mode.apply (m : Mode) (v : Triple) : Triple :=
  ⟨!v.a,v.b ^^ m.flip,v.c ^^ m.offset ^^ (m.carry && v.a) ^^ (m.control && v.b)⟩

/-- C's change in two trips survives every choice of phase. -/
def Mode.twice (m : Mode) := m.carry ^^ (m.flip && m.control)

theorem Mode.double (m : Mode) (v : Triple) :
    m.apply (m.apply v)=⟨v.a,v.b,v.c ^^ m.twice⟩ := by
  rcases m with ⟨d,e,f,g⟩
  rcases v with ⟨a,b,c⟩
  cases d <;> cases e <;> cases f <;> cases g <;> cases a <;> cases b <;> cases c <;>
    decide +kernel

theorem Affine.reduced (u : Affine) (v : Triple)
    (a : (u.apply v).a=(!v.a)) (b : (u.apply (u.apply v)).b=v.b) :
    ∀ w, u.apply w=u.mode.apply w := by
  have x : u.x=true := (show ∀ p q : Bool,(p ^^ q)=(!p) → q=true by decide) _ _ a
  have p : u.p=false := by
    simp only [apply,x,Bool.xor_true] at b
    exact (show ∀ a b y p : Bool,
      (b ^^ y ^^ (p && a) ^^ y ^^ (p && (!a)))=b → p=false by decide) _ _ _ _ b
  intro w
  simp [apply,mode,Mode.apply,x,p]

end Rule30.ForwardBalance
