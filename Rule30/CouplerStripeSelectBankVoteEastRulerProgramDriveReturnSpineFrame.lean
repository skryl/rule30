import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineWrite

/-! Place a literal at a rank determined solely by the
already loaded prefix. This location persists in the
edited hierarchy. The next location is strictly fresh. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


structure Frame where
  row : Row
  left : Int

def base (x : Row) : Frame := ⟨x,0⟩

def Frame.list (p : Frame) (j s : Nat) := levels p.row j p.left s
def Frame.pos (p : Frame) (j s k : Nat) := Bridge.marker (p.list j s k)

def plant (x : Row) (o : Int) (b : Bool) : Row := fun i => if i=o then b else x i

def put (p : Frame) (j s k : Nat) (b : Bool) : Frame :=
  let o := p.pos j s k
  ⟨plant p.row o b,if b then o else p.left⟩

structure Valid (p : Frame) (j s : Nat) : Prop where
  east : emptyEast p.row j
  left : Flow.Edge p.row p.left
  high : Flow.Beacon p.row j
  clock : Clock p.row s

def Fresh (p : Frame) (j s k : Nat) := p.pos j s k<p.left

variable {x : Row} {p r : Frame} {j s k d : Nat} {b : Bool}
  {o : Int} {q : Nat → Bridge.Point}

theorem ready (h : Seed x j) (c : Clock x s) : Valid (base x) j s :=
  ⟨h.east,edge h,beacon h,c⟩

theorem Valid.field (v : Valid p j s) : Field p.row s (p.list j s) :=
  existsField v.east v.left v.clock

theorem Valid.deep (v : Valid p j s) (k : Nat) : p.pos j s k< -14-↑k :=
  v.field.deep k

theorem Valid.order (v : Valid p j s) (l : k<d) : p.pos j s d<p.pos j s k :=
  v.field.nearer l

theorem Valid.near (v : Valid p j s) (k : Nat) :
    p.left-2*↑(pulse s k)≤p.pos j s k := by
  let t := pulse s k
  let a := p.left-2*↑t
  have g := found v.east (complete v.east v.left (atTime v.clock k).1
    (Int.le_refl a))
  have y := g.unique (v.field.mark k)
  change a≤Bridge.marker (p.list j s k)
  rw [←y,locate]
  omega

theorem fresh (h : Seed x j) (c : Clock x s) (k : Nat) : Fresh (base x) j s k := by
  have z := (ready h c).deep k
  change (base x).pos j s k<0
  omega

theorem old (h : Seed x j) (a : Ranks x s q) (k : Nat) :
    (base x).pos j s k=Bridge.marker (q k) :=
  ((ready h a.clock).field.mark k).unique (reference h a k)

theorem set (p : Frame) (j s k : Nat) (b : Bool) :
    (put p j s k b).row (p.pos j s k)=b := by simp [put,plant]

theorem kept (p : Frame) (j s k : Nat) (b : Bool) (i : Int) (l : i≠p.pos j s k) :
    (put p j s k b).row i=p.row i := by simp [put,plant,l]

theorem higher (p : Frame) (j s k : Nat) (b : Bool) :
    Shared (p.pos j s k+1) (put p j s k b).row p.row :=
  fun i l => kept p j s k b i (by omega)

theorem Valid.putValid (v : Valid p j s) (f : Fresh p j s k) (b : Bool) :
    Valid (put p j s k b) j s := by
  have z := v.deep k
  have e := higher p j s k b
  refine ⟨fun i l => (e i (by omega)).trans (v.east i l),?_,
    Flow.inherits v.high e (by omega),v.field.stableClock (k:=k) e⟩
  unfold Fresh at f
  cases b with
  | false =>
    change Flow.Edge _ p.left
    refine ⟨(kept p j s k false p.left (by omega)).trans v.left.1,?_⟩
    intro i l
    by_cases u : i=p.pos j s k
    · rw [u,set]
    exact (kept _ _ _ _ _ _ u).trans (v.left.2 i l)
  | true =>
    change Flow.Edge _ (p.pos j s k)
    exact ⟨set p j s k true,fun i l => (kept _ _ _ _ _ _ (by omega)).trans
      (v.left.2 i (by omega))⟩

theorem Valid.prefix (v : Valid p j s) (f : Fresh p j s k) (b : Bool) (l : d≤k) :
    (put p j s k b).pos j s d=p.pos j s d :=
  v.field.prefix (v.putValid f b).field (higher p j s k b) l

theorem Valid.next (v : Valid p j s) (f : Fresh p j s k) (b : Bool) :
    Fresh (put p j s k b) j s (k+1) := by
  have z := (v.putValid f b).order (Nat.lt_succ_self k)
  rw [v.prefix f b (Nat.le_refl _)] at z
  unfold Fresh at *
  have q : p.pos j s k≤(put p j s k b).left := by
    simp only [put]
    split <;> omega
  exact Int.lt_of_lt_of_le z q

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
