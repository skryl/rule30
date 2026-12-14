import Rule30.ForwardRegisterReplay

/-!
A two-tick addressed write requiring no assumptions about nearby
cells. D is the literal first record. The other is the parity of D
and B, with a staggered readout. The decision is B XOR C. The new
D feeds the next addressed write. The entire sequence of writes can
be sampled twice with the same data and all the same outcomes.
-/
namespace Rule30.ForwardRegister
open RingScan

structure Pair where
  left : Bool
  right : Bool
  deriving DecidableEq, Repr

structure Port where
  aux : Bool
  side : Bool
  before : Pair
  deriving DecidableEq, Repr

def Pair.get (p : Pair) (a : Bool) := if a then p.right else p.left
def Port.after (p : Port) (x : Bool) : Pair :=
  ⟨p.before.left ^^ ((x || p.aux) && !p.side),
   p.before.right ^^ ((x || p.aux) && p.side)⟩

def lead (y : Tape) (u r : Nat) := steps y (2*r) (u+4*r)
def port (y : Tape) (u r : Nat) : Port :=
  let z := steps y (2*r)
  let a := u+4*r
  ⟨z (a+1),z (a+2) ^^ z (a+3),⟨z (a+4),z (a+4) ^^ z (a+2)⟩⟩
def output (y : Tape) (u r : Nat) : Pair :=
  let d := lead y u (r+1)
  ⟨d,d ^^ steps y (2*r+1) (u+4*r+2)⟩

theorem Port.select (p : Port) (x : Bool) :
    (p.after x).get p.side=(p.before.get p.side ^^ (x || p.aux)) ∧
    (p.after x).get (!p.side)=p.before.get (!p.side) := by
  cases p with
  | mk a q v => cases q <;> simp [after,Pair.get]

private theorem local_gate : ∀ x a b c d : Bool,
    let r := b ^^ (a || x)
    let s := c ^^ (b || a)
    let z := (d ^^ (c || b)) ^^ (s || r)
    (⟨z,z ^^ r⟩ : Pair)=(Port.mk a (b ^^ c) ⟨d,d ^^ b⟩).after x := by decide

theorem gate (y : Tape) (u r : Nat) :
    output y u r=(port y u r).after (lead y u r) := by
  let a := u+4*r
  let z := steps y (2*r)
  unfold output port lead
  rw [show 2*(r+1)=2*r+2 by omega,show u+4*(r+1)=u+4*r+4 by omega]
  exact local_gate (z a) (z (a+1)) (z (a+2)) (z (a+3)) (z (a+4))

theorem selected (y : Tape) (u r : Nat) :
    let p := port y u r
    let z := output y u r
    z.get p.side=(p.before.get p.side ^^ (lead y u r || p.aux)) ∧
    z.get (!p.side)=p.before.get (!p.side) ∧
    lead y u (r+1)=z.left := by
  dsimp only
  have a := (port y u r).select (lead y u r)
  rw [gate]
  exact ⟨a.1,a.2,congrArg Pair.left (gate y u r)⟩

namespace Clock
variable {b : Board} {g k r : Nat} {y : Tape}

theorem reaches (h : Clock b g) (e : b.Stem y k) (l : 4*r<b.W) :
    lead (steps y g) b.u r=lead y b.u r :=
  h.replay e (by omega) l

theorem repeat_port (h : Clock b g) (e : b.Stem y k) (l : 4*r+4<b.W) :
    port (steps y g) b.u r=port y b.u r := by
  have a (j : Nat) (e' : j≤4) :
      steps (steps y g) (2*r) (b.u+4*r+j)=steps y (2*r) (b.u+4*r+j) := by
    rw [Nat.add_assoc]
    exact h.replay e (by omega) (by omega)
  simp only [port,a 1 (by decide),a 2 (by decide),a 3 (by decide),a 4 (by decide)]

theorem two_sweeps (h : Clock b g) (e : b.Stem y k) (l : 4*r+4<b.W) :
    let p := port y b.u r
    let z := output y b.u r
    let f := steps y g
    port f b.u r=p ∧ output f b.u r=z ∧
    z.get p.side=(p.before.get p.side ^^ (lead y b.u r || p.aux)) ∧
    z.get (!p.side)=p.before.get (!p.side) ∧
    lead f b.u (r+1)=z.left ∧
    output f b.u (r+1)=(port f b.u (r+1)).after z.left := by
  have p := h.repeat_port e l
  have a : output (steps y g) b.u r=output y b.u r := by
    rw [gate,gate,p,h.reaches e (by omega : 4*r<b.W)]
  have c := selected y b.u r
  have d : lead (steps y g) b.u (r+1)=(output y b.u r).left :=
    congrArg Pair.left a
  exact ⟨p,a,c.1,c.2.1,d,by rw [gate,d]⟩

end Clock
end Rule30.ForwardRegister
