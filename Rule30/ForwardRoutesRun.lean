import Rule30.ForwardRoutesCycle

/-!
The sample sequence is load, selective write, read back C into D,
correct C, and finish by rewriting B and correcting D. At every
stage at most one bit in each pair changes. The whole finish, on
exactly the same four cells, recurs at the following load.
-/
namespace Rule30.ForwardRoutes
open RingScan ForwardReach
open ForwardWall (Through)

def Board.address (b : Board) (v : Cells) := v.b ^^ b.scheme.swap

def Law (b : Board) (g : Nat → Cells) (next : Cells) :=
  let v := g b.load
  let s := g b.route
  let r := g (b.readC v.a)
  let c := g (b.correct v.a)
  let f := g (b.finish v.a)
  b.load < b.route ∧ b.route < b.readC v.a ∧ b.readC v.a < b.correct v.a ∧
  b.correct v.a < b.finish v.a ∧ b.finish v.a < b.period ∧
  s=b.scheme.select v ∧ r=b.scheme.merge s ∧
  c={r with c := upC (b.mode v.a) v} ∧
  f={c with b := !c.b, d := upD (b.mode v.a) v} ∧ next=f

variable {b : Board} {z : Tape}

theorem Active.run (h : Active b) (a : Through z b.base b.d) :
    Law b (b.frame z) (b.input (steps z b.period)) := by
  have l := b.bound
  have g := h.span
  have base : b.input z = entry b.slot.code (b.slot.atContact z).index b.scheme.load :=
    h.sample a _ (by omega)
  let v := b.input z
  obtain ⟨m,n,o,p,u,y,f⟩ :=
    (verified b.slot.code).2 b.flip (b.mode v.a) (b.slot.atContact z).index
  have base' := base.symm
  change entry b.slot.code (b.slot.atContact z).index (plan b.slot.code b.flip).load = v
    at base'
  rw [base'] at m n o p u y f
  rw [show plan b.slot.code b.flip=b.scheme from rfl] at m n o p u y f
  have r := (h.early a).2.2
  have x : b.frame z (b.readC v.a) = b.scheme.merge (b.scheme.select v) :=
    (h.sample a _ (by omega)).trans u
  have w : b.frame z (b.correct v.a) =
      {(b.scheme.merge (b.scheme.select v)) with c := upC (b.mode v.a) v} :=
    (h.sample a _ (by omega)).trans y
  have e : b.frame z (b.finish v.a) = b.next v :=
    (h.sample a _ p).trans f
  have t : b.load<b.route ∧ b.route<b.readC v.a ∧ b.readC v.a<b.correct v.a ∧
      b.correct v.a<b.finish v.a ∧ b.finish v.a<b.period := by
    unfold Board.load Board.route Board.readC Board.correct Board.finish
    omega
  obtain ⟨q₀,q₁,q₂,q₃,q₄⟩ := t
  refine ⟨q₀,q₁,q₂,q₃,q₄,r,?_,?_,?_,?_⟩
  · rw [r]
    exact x
  · rw [show b.frame z b.load=v from rfl,x]
    exact w
  · rw [show b.frame z b.load=v from rfl,e,w]
    rfl
  · exact (h.reload a).trans e.symm

theorem Active.ended (h : Active b) (a : Through z b.base b.d) :
    let f := b.finish (b.input z).a
    f < b.period ∧ b.input (steps z b.period) = b.frame z f := by
  obtain ⟨_,_,_,_,m,_,_,_,_,n⟩ := h.run a
  exact ⟨m,n⟩

theorem Active.transfer (h : Active b) (a : Through z b.base b.d) :
    let f := b.frame z (b.finish (b.input z).a)
    let s := b.frame (steps z b.period) b.route
    b.address f=(!b.address (b.input z)) ∧
    s.a=(!f.a) ∧ s.b=f.b ∧ s.c=(f.c ^^ b.address f) ∧ s.d=(f.d ^^ !b.address f) := by
  dsimp only
  have t : Through (steps z b.period) b.base b.d := h.circuit.refresh a
  rw [←(h.ended a).2,(h.early t).2.2]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  rw [Board.address,Board.address,(h.invert a).2,Bool.not_xor]

theorem combined (p : Plan) (v : Cells) :
    (p.merge (p.select v)).d = (!(v.c ^^ v.d) ^^ p.sign) := by
  simp only [Plan.merge,Plan.select]
  cases v.c <;> cases v.d <;> cases v.b <;> cases p.swap <;> rfl

theorem Active.parity (h : Active b) (a : Through z b.base b.d) :
    let v := b.input z
    (b.frame z (b.readC v.a)).d = (!(v.c ^^ v.d) ^^ b.scheme.sign) := by
  obtain ⟨_,_,_,_,_,e,f,_⟩ := h.run a
  rw [e] at f
  exact (congrArg Cells.d f).trans (combined b.scheme (b.input z))

end Rule30.ForwardRoutes
