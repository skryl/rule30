import Rule30.ForwardCarryRead

/-!
Arbitrarily many active levels with no allocation bound on a single
38-cell orbit. At each level the written site selects the next pair,
returns as the next input, and controls a carry to the next level.
All reads below refer to ordinary Rule 30 spacetime.
-/
namespace Rule30.ForwardCarry
open RingScan ForwardReach
open ForwardWall (Through Root strip rays actual State Word flipSite)

/-- The last operation of the controller has written a high command
at ray 8 while preserving Y. -/
def Commit (x : Row) (y : Bool) (t : Nat) :=
  let a := strip (rays x (t-8)) 1
  let b := strip (rays x t) 1
  a.state.address=true ∧ a.p.y=y ∧ a.p.z=false ∧
  (strip (rays x (t-8+2)) 1).h.a=false ∧ b.p.y=y ∧ b.p.z=true ∧ rays x t 8=true

/-- One complete operation, return and following choice. -/
def Operation (x : Row) (g : Gate) (t p : Nat) :=
  let a := g.read (rays x (t+g.load))
  let b := g.read (rays x (t+g.write))
  let c := g.read (rays x (t+g.use))
  let d := g.read (rays x (t+p+g.load))
  let e := g.read (rays x (t+p+g.write))
  let f := g.read (rays x (t+p+g.use))
  b.a=(!a.a) ∧ b.b=a.b ∧ c.a=b.a ∧ c.b=a.b ∧
  g.plan.secondary c=(g.plan.secondary b).toggle b.a ∧
  d.a=b.a ∧ e.a=(!b.a) ∧ e.b=d.b ∧
  g.plan.secondary f=(g.plan.secondary e).toggle (!b.a)

def Transfer (x : Row) (y : Bool) (i t : Nat) :=
  let g := station y i
  let u := (station y (i+1)).site
  let a := rays x (t+g.write)
  let b := rays x (t+period i+g.write)
  b g.site=(!a g.site) ∧ b u=(a u ^^ (a g.site ^^ mask y i g.write))

theorem commit (y : Bool) (i k : Nat) :
    Commit (row (seed y)) y (period i*(k+1)) := by
  let t := period i*(k+1)
  have h : 8≤t := by
    have := long i
    unfold t
    rw [Nat.mul_succ]
    omega
  have a : Root (seed y) := (program_loaded y true).controller.1
  have g := launch y i (k+1)
  have c : strip (steps (seed y) t) 1=(current y true).word := by
    change strip (rowAt (seed y) i (k+1)) 1=_
    rw [(g.header.short (show 1+9≤(station y i).d by have := g.range;omega)).word]
    exact (program_loaded y true).controller.2
  have v : strip (steps (seed y) (t-8)) 1=(previous y true).word := by
    have z := ((a.all (t-8)).unbroken 64).law (Nat.le_refl _)
    rw [←steps_add,Word.every,show t-8+64=t+56 by omega,steps_add] at z
    rw [←z,((a.all t).unbroken 56).law (Nat.le_refl _),c]
    exact State.schedule _ 7
  have p : (strip (steps (seed y) (t-8+2)) 1).h.a=false := by
    rw [steps_add,((a.all (t-8)).unbroken 2).law (Nat.le_refl _),v,
      (State.physical _).1,(recent_write y true).1]
    rfl
  obtain ⟨j,f,u,_⟩ := recent_write y true
  change Commit _ _ t
  simp only [Commit,actual]
  rw [v,p,c]
  exact ⟨j,f,u,rfl,rfl,rfl,g.command⟩

theorem recurring (y : Bool) (i k : Nat) :
    Operation (row (seed y)) (station y i) (period i*k) (period i) := by
  have h : On y i 0 (seed y) := reference _ _ 0
  have a := h.kept k
  have b := operation y i k
  have c := operation y i (k+1)
  have d := h.next_choice k
  dsimp only at a b c d
  unfold Operation
  simp only [actual,←Nat.mul_succ,steps_add (seed y) (period i*k),
    steps_add (seed y) (period i*(k+1))]
  refine ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,b.2.2.2.2.2,a.2.2.2.2,?_,c.2.2.1,d⟩
  have e := c.2.1
  rw [a.2.2.2.2] at e
  exact e

theorem carrying (y : Bool) (i k : Nat) :
    Transfer (row (seed y)) y i (period i*k) := by
  unfold Transfer
  simp only [actual,←Nat.mul_succ,steps_add (seed y) (period i*k),
    steps_add (seed y) (period i*(k+1))]
  exact written_carry y i k

theorem machine (y : Bool) (i k : Nat) :
    let x := row (seed y)
    let g := station y i
    let t := period i*(k+1)
    i+12839≤g.d ∧ t+g.use<t+period i ∧ Commit x y t ∧
    Operation x g t (period i) ∧ Transfer x y i t := by
  obtain ⟨_,a,b⟩ := location y i
  exact ⟨a,Nat.add_lt_add_left b _,commit y i k,recurring y i (k+1),carrying y i (k+1)⟩

/-- All four raw bits can be replaced at an actual write. The first bit
controls every subsequent choice by alternating. All four are recoverable. -/
theorem arbitrary (y : Bool) (i k : Nat) (v : Cells) :
    let g := station y i
    let z := insert y i g.write v
    let w := rowAt z i k
    g.read z=v ∧
    g.output (steps w (g.use-g.write))=(g.output w).toggle (w g.site) ∧
    (g.read (rowAt z i (k+1))).a=(!(g.read w).a) ∧
    recover y i g.write (g.read w) k=v := by
  obtain ⟨h,b⟩ := inserted y i (station y i).write v
  refine ⟨b,(h.trigger k).1,?_,(h.recover k).trans b⟩
  dsimp only
  rw [h.next,recurrence]

end Rule30.ForwardCarry
