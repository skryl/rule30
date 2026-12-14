import Rule30.CompassDuplexRail

/-!
Six adjacent raw bits. After two ticks D records the carry or
borrow. After four ticks the original C and D are restored and
the result selects an operation on F. At the next 310-tick
boundary the two-tick result is the new D.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex
open Ruler
open Plan.Packed (join join_left join_right)
open Four (sweep)

structure Port where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  deriving DecidableEq, Repr

def raw (x : Row) : Port := ⟨x 8,x 7,x 6,x 5,x 4,x 3⟩

namespace Port

def code (s : Port) :=
  32*s.a.toNat+16*s.b.toNat+8*s.c.toNat+4*s.d.toNat+2*s.e.toNat+s.f.toNat

def decode (w : Nat) : Port :=
  ⟨w.testBit 5,w.testBit 4,w.testBit 3,w.testBit 2,w.testBit 1,w.testBit 0⟩

def start (s : Port) := join 1 6 s.code stream

def play (s : Port) (t : Nat) := decode (sweep 1 s.start t)

def low (s : Port) := s.c.toNat+2*s.d.toNat

def carry (s : Port) := s.b==s.c

def scratch (s : Port) : Port :=
  { s with
    d := s.d ^^ (s.a && s.carry)
    e := s.e ^^ ((s.d==s.c) && (s.a || s.b))
    f := s.f ^^ ((s.e==s.d) && (s.b || s.c)) }

def op (s : Port) :=
  if s.a then if s.b then !s.d else s.c && s.d
  else s.b && (s.c==s.d)

def commit (s : Port) : Port :=
  { s with
    a := !s.a
    b := s.b ^^ (!s.a)
    e := s.e ^^ (s.a && s.carry)
    f := s.f ^^ s.op }

def high (s : Port) :=
  if s.b then if s.e then s.c || s.d else (!s.c) && s.d
  else if s.e then s.c && (!s.d) else (!s.c) || s.d

def advance (s : Port) : Port :=
  { s with c := !s.c, d := s.d ^^ s.carry, f := s.f ^^ s.high }

theorem arithmetic (s : Port) :
    s.advance.low=(s.low + if s.b then 1 else 3)%4 := by
  obtain ⟨a,b,c,d,e,f⟩ := s
  cases b <;> cases c <;> cases d <;> simp [advance,low,carry]

private theorem correct (s : Port) : decode s.code=s := by
  obtain ⟨a,b,c,d,e,f⟩ := s
  exact (show ∀ a b c d e f : Bool, decode (code ⟨a,b,c,d,e,f⟩)=⟨a,b,c,d,e,f⟩
    by decide +kernel) a b c d e f

private theorem raw_bit (x : Row) (i : Nat) (h : i<6) :
    x (3+i)=(raw x).code.testBit i := by
  have e := correct (raw x)
  match i with
  | 0 => exact (congrArg Port.f e).symm
  | 1 => exact (congrArg Port.e e).symm
  | 2 => exact (congrArg Port.d e).symm
  | 3 => exact (congrArg Port.c e).symm
  | 4 => exact (congrArg Port.b e).symm
  | 5 => exact (congrArg Port.a e).symm
  | k+6 => omega

theorem run {x : Row} (h : East x 0) (t : Nat) (ht : t≤310) :
    raw (frame x t)=(raw x).play t := by
  have init : ∀ i : Nat, i<6+2*t → x (3+i)=(raw x).start.testBit i := by
    intro i hi
    rw [start]
    by_cases l : i<6
    · rw [raw_bit x i l]
      simpa [Plan.Packed.bit] using
        (join_left (L:=1) (j:=0) (x:=(raw x).code) (y:=stream) (by decide) l).symm
    have r := join_right (L:=1) (j:=0) (x:=(raw x).code) (y:=stream)
      (n:=6) (i:=i) (by omega)
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at r
    rw [r,stream.bit _ (by omega),h _ (by omega),show (3:Int)+i=9+↑(i-6:Nat) by omega]
  have out := clip t 6 init
  exact congrArg (fun g : Fin 6 → Bool => Port.mk (g 5) (g 4) (g 3) (g 2) (g 1) (g 0))
    (show (fun i : Fin 6 => frame x t (3+i.val))=
      fun i : Fin 6 => (sweep 1 (raw x).start t).testBit i.val from
        funext fun i => out i.val i.isLt)

theorem early (s : Port) : s.play 2=s.scratch ∧ s.play 4=s.commit := by
  obtain ⟨a,b,c,d,e,f⟩ := s
  have h : ∀ a b c d e f : Bool, let q : Port := ⟨a,b,c,d,e,f⟩
      q.play 2=q.scratch ∧ q.play 4=q.commit := by decide +kernel
  exact h a b c d e f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem late (s : Port) (h : s.a=true) : s.play 310=s.advance := by
  obtain ⟨a,b,c,d,e,f⟩ := s
  change a=true at h
  subst a
  have ok : ∀ b c d e f : Bool, let q : Port := ⟨true,b,c,d,e,f⟩
      q.play 310=q.advance := by decide +kernel
  exact ok b c d e f

end Port

structure Armed (x : Row) : Prop where
  east : East x 0
  enable : x 8=true

variable {x : Row}

theorem Armed.round (h : Armed x) : raw (frame x 310)=(raw x).advance :=
  (Port.run h.east _ (by decide)).trans ((raw x).late h.enable)

set_option maxRecDepth 5000 in
theorem Armed.returns (h : Armed x) : Armed (frame x 310) :=
  ⟨h.east.round,(congrArg Port.a h.round).trans h.enable⟩

theorem Armed.always (h : Armed x) (n : Nat) : Armed (frame x (310*n)) := by
  induction n with
  | zero => rw [Nat.mul_zero,origin]; exact h
  | succ n ih => rw [Nat.mul_succ,add]; exact ih.returns

/-- The original two operands are restored at tick 4. The carry
bit observed at tick 2 is used again at tick 310. The proof holds
for every suffix, through every pass of the same autonomous run. -/
theorem Armed.transaction (h : Armed x) (n : Nat) :
    let t := 310*n
    let s := raw (frame x t)
    let u := raw (frame x (t+2))
    let v := raw (frame x (t+4))
    let w := raw (frame x (t+310))
    u.d=(s.d ^^ s.carry) ∧
    v.a=false ∧ v.b=s.b ∧ v.c=s.c ∧ v.d=s.d ∧
    v.e=(s.e ^^ s.carry) ∧ v.f=(s.f ^^ (if s.b then !s.d else s.c && s.d)) ∧
    w=s.advance ∧ w.d=u.d ∧ w.low=(s.low+if s.b then 1 else 3)%4 := by
  have g := h.always n
  have e : (raw (frame x (310*n))).a=true := g.enable
  obtain ⟨one,two⟩ := (raw (frame x (310*n))).early
  dsimp only
  rw [add,add,add,Port.run g.east 2 (by decide),Port.run g.east 4 (by decide),
    one,two,g.round]
  refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl,?_,Port.arithmetic _⟩ <;>
    simp [Port.scratch,Port.commit,Port.op,e,Port.advance]

end Rule30.Rotor.Front.Pair.Compass.Duplex
