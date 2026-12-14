import Rule30.WatchHeadLoop

/-!
A list of Boolean operations can be repeated whenever a family of
read heads implements each transition on the same representation.
-/
namespace Rule30.Watched.Control.Motion.Head

open FeedRail

abbrev Gate := Bool → Bool

def compute : List Gate → Bool → Bool
  | [],b => b
  | f::fs,b => compute fs (f b)

def repeatValue (fs : List Gate) (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => compute fs (repeatValue fs b k)

structure Drive (α : Type) where
  meaning : α → Gate
  shape : Nat → Bool → Prop
  cell : Nat
  literal : Bool → Nat → Nat
  act : α → Block
  valid : ∀ b z,shape (literal b z) b
  value : ∀ {x b},shape x b → x.testBit cell=b
  pos : ∀ f,0<(act f).span
  ok : ∀ {x b},shape x b → ∀ f,(act f).good x ∧ shape ((act f).update x) (meaning f b)

namespace Drive

variable {α : Type}

def text (d : Drive α) (fs : List α) := Block.chain (fs.map d.act)
def forever (d : Drive α) (fs : List α) (x : Nat) := (d.text fs).source x

variable {d : Drive α} {x : Nat} {b : Bool} {fs : List α}

theorem append (d : Drive α) (fs gs : List α) :
    d.text (fs++gs)=(d.text fs).next (d.text gs) := by
  rw [text,List.map_append,Block.chain_append]
  rfl

theorem positive (d : Drive α) (ne : fs≠[]) : 0<(d.text fs).span := by
  cases fs with
  | nil => exact False.elim (ne rfl)
  | cons f fs =>
    change 0<(d.act f).span+(d.text fs).span
    have := d.pos f
    omega

theorem execute (e : d.shape x b) (fs : List α) :
    (d.text fs).good x ∧ d.shape ((d.text fs).update x) (compute (fs.map d.meaning) b) := by
  induction fs generalizing x b with
  | nil => exact ⟨trivial,e⟩
  | cons f fs ih =>
    obtain ⟨a,c⟩ := d.ok e f
    obtain ⟨u,v⟩ := ih c
    exact ⟨⟨a,u⟩,v⟩

theorem again (e : d.shape x b) (fs : List α) (k : Nat) :
    d.shape ((d.text fs).payload x k) (repeatValue (fs.map d.meaning) b k) := by
  induction k with
  | zero => exact e
  | succ k ih => exact (execute ih fs).2

theorem returns (e : d.shape x b) (ne : fs≠[]) (k : Nat) :
    let m := d.text fs
    Vault.frame (d.forever fs x) (k*m.steps) (k*m.span)=m.source (m.payload x k) :=
  Block.repeats (d.positive ne) (fun i => (execute (again e fs i) fs).1) k

theorem fixed (d : Drive α) (ne : fs≠[]) :
    let m := d.text fs
    ∃ a p : Nat, ∃ gt : 0<p, a+p≤m.margin+2^(2*m.steps) ∧
      ∀ (x : Code Nat) (w : List Bool), (m.code a p gt x).row w=d.forever fs (x w) :=
  Block.fixed (d.positive ne) (execute (d.valid false 0) fs).1

theorem visit (e : d.shape x b) (us vs : List α) (f : α) (k : Nat) :
    let fs := us++f::vs
    let m := d.text fs
    let a := d.text us
    let z := Vault.frame (d.forever fs x) (k*m.steps+a.steps) (k*m.span+a.span)
    let u := compute (us.map d.meaning) (repeatValue (fs.map d.meaning) b k)
    ∃ y,d.shape y u ∧ z=build ((d.act f).route ((d.text vs).route m.loop)) y := by
  let fs := us++f::vs
  let m := d.text fs
  obtain ⟨a,c⟩ := execute (again e fs k) us
  have v := returns (fs:=fs) e (by simp [fs]) k
  have w : m.loop=(d.text us).route ((d.act f).route ((d.text vs).route m.loop)) := by
    conv => lhs;rw [←Block.close (m:=m) (d.positive (by simp [fs]))]
    exact congrArg (fun g : Block => g.route m.loop) (d.append us (f::vs))
  dsimp only at v ⊢
  refine ⟨_,c,?_⟩
  rw [←Vault.frames,v,Block.source]
  conv => lhs;rw [w,(d.text us).done a]

theorem feedback (e : d.shape x b) (us vs : List α) (f : α) (k : Nat) :
    let fs := us++f::vs
    let m := d.text fs
    let a := d.text us
    let z := Vault.frame (d.forever fs x) (k*m.steps+a.steps) (k*m.span+a.span)
    let u := compute (us.map d.meaning) (repeatValue (fs.map d.meaning) b k)
    let w := Vault.frame z (d.act f).steps (d.act f).span
    z (1+↑d.cell)=u ∧ w (1+↑d.cell)=d.meaning f (z (1+↑d.cell)) := by
  obtain ⟨y,c,t⟩ := visit e us vs f k
  obtain ⟨r,a⟩ := d.ok c f
  dsimp only at t ⊢
  rw [t,(d.act f).done r,Control.right,Control.right,d.value c,d.value a]
  exact ⟨rfl,rfl⟩

end Drive
end Rule30.Watched.Control.Motion.Head
