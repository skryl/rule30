import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineFrame

/-! Load an arbitrary finite list of literals at consecutive
ranks of the final orbit. Each new address is computed from
the preceding prefix before consulting its own literal. The
construction never requests any desired trajectory output. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def load (p : Frame) (j s k : Nat) : List Bool → Frame
  | [] => p
  | b::bs => load (put p j s k b) j s (k+1) bs

structure Image (p r : Frame) (j s k : Nat) (bs : List Bool) : Prop where
  valid : Valid r j s
  untouched : Shared (p.pos j s k+1) r.row p.row
  through : ∀d,d≤k → r.pos j s d=p.pos j s d
  input : ∀n (l : n<bs.length),r.row (r.pos j s (k+n))=bs[n]
  gaps : ∀n,n<bs.length → blankGap r.row (r.pos j s (k+n)) (r.pos j s (k+n+1))
  next : Fresh r j s (k+bs.length)
  bound : p.left+2*↑(pulse s k)≤r.left+2*↑(pulse s (k+bs.length))

variable {p r : Frame} {j s k : Nat} {bs : List Bool} {b : Bool}

theorem Image.cons (v : Valid p j s) (f : Fresh p j s k)
    (z : Image (put p j s k b) r j s (k+1) bs) : Image p r j s k (b::bs) := by
  have u := v.putValid f b
  have q := u.order (show k<k+1 by omega)
  rw [v.prefix f b (Nat.le_refl _)] at q
  have g := z.through k (by omega)
  rw [v.prefix f b (Nat.le_refl _)] at g
  have a : p.pos j s k≤(put p j s k b).left := by
    unfold Fresh at f
    simp only [put]
    split <;> omega
  have t : k+(b::bs).length=k+1+bs.length := by simp;omega
  refine ⟨z.valid,?_,?_,?_,?_,?_,?_⟩
  · exact fun i l => (z.untouched i (by omega)).trans (higher p j s k b i l)
  · intro d l
    exact (z.through d (by omega)).trans (v.prefix f b l)
  · intro n l
    cases n with
    | zero =>
      rw [Nat.add_zero,g,z.untouched _ (by omega),set]
      rfl
    | succ n =>
      rw [show k+(n+1)=k+1+n by omega]
      exact z.input n (by simpa using l)
  · intro n l
    cases n with
    | zero =>
      rw [Nat.add_zero,g,z.through (k+1) (Nat.le_refl _)]
      intro i lo hi
      rw [z.untouched _ (by omega),u.left.2 _ (by omega)]
    | succ n =>
      rw [show k+(n+1)=k+1+n by omega]
      exact z.gaps n (by simpa using l)
  · rw [t];exact z.next
  rw [t]
  have l := z.bound
  have w := v.near k
  rw [twice] at l
  omega

theorem compile (v : Valid p j s) (f : Fresh p j s k) (bs : List Bool) :
    Image p (load p j s k bs) j s k bs := by
  induction bs generalizing p k with
  | nil =>
    exact ⟨v,fun _ _ => rfl,fun _ _ => rfl,fun _ l => False.elim (by simp at l),
      fun _ l => False.elim (by simp at l),f,Int.le_refl _⟩
  | cons b bs ih =>
    rw [load]
    exact Image.cons v f (ih (v.putValid f b) (v.next f b))

theorem split (p : Frame) (j s k : Nat) (bs ds : List Bool) :
    load p j s k (bs++ds)=load (load p j s k bs) j s (k+bs.length) ds := by
  induction bs generalizing p k with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append,load,ih,load,show k+(b::bs).length=k+1+bs.length by simp;omega]

theorem independent (v : Valid p j s) (f : Fresh p j s k)
    (before after : List Bool) :
    let a := load p j s k before
    let y := load p j s k (before++after)
    y.pos j s (k+before.length)=a.pos j s (k+before.length) ∧
    Shared (a.pos j s (k+before.length)+1) y.row a.row := by
  have z := compile v f before
  have g := compile z.valid z.next after
  dsimp only
  rw [split]
  exact ⟨g.through _ (Nat.le_refl _),g.untouched⟩

theorem markerPin (v : Valid p j s) (f : Fresh p j s k)
    (before after : List Bool) (b : Bool) :
    let a := load p j s k before
    let y := load p j s k (before++b::after)
    y.row (a.pos j s (k+before.length))=b := by
  have z := compile v f before
  have g := compile z.valid z.next (b::after)
  dsimp only
  rw [split,←g.through _ (Nat.le_refl _)]
  exact g.input 0 (by simp)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
