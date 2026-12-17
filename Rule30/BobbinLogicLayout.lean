import Rule30.BobbinLogicSplit
import Rule30.BobbinLogicPackets

/-! An arbitrary block encoding in the original residue FIFO. Different
lengths are allowed. To distinguish even 10 from 01 the two words must
not commute. We only need this elementary condition on the output. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

structure Layout where
  write : Digit
  left : Tape
  cell : Bool → Tape
  right : Tape

def Layout.distinct (c : Layout) :=
  c.cell true++c.cell false≠c.cell false++c.cell true

def Layout.code (c : Layout) (u : Word) := u.flatMap c.cell
def Layout.load (c : Layout) (u : Word) : State := ⟨c.write,c.left++c.code u++c.right⟩

variable {c : Layout} {f g : Bool → Bool → Word}

theorem Layout.join (c : Layout) (u v : Word) : c.code (u++v)=c.code u++c.code v :=
  List.flatMap_append

private def Uniform (c : Layout) (f : Bool → Bool → Word) :=
  ∀a b x y,(c.code (f a b)).length=(c.code (f x y)).length ∧
    (c.code (f a b)=c.code (f x y) → f a b=f x y)

private theorem Uniform.concat (e : Uniform c f) (d : Uniform c g) :
    Uniform c (fun a b => f a b++g a b) := by
  intro a b x y
  obtain ⟨l,h⟩ := e a b x y
  obtain ⟨r,k⟩ := d a b x y
  rw [Layout.join,Layout.join,List.length_append,List.length_append,l,r]
  refine ⟨rfl,?_⟩
  intro p
  obtain ⟨m,n⟩ := List.append_inj p l
  dsimp only
  rw [h m,k n]

private theorem constant (c : Layout) (w : Word) : Uniform c (fun _ _ => w) :=
  fun _ _ _ _ => ⟨rfl,fun _ => rfl⟩

private theorem toggle (h : c.distinct) (f : Bool → Bool → Bool) :
    Uniform c (fun a b => [!(f a b),f a b]) := by
  intro a b x y
  dsimp only
  unfold Layout.distinct at h
  cases f a b <;> cases f x y <;>
    simp [Layout.code,h,Ne.symm h,Nat.add_comm]

private theorem group (h : c.distinct) (both : Bool) :
    Uniform c (request both) ∧ Uniform c (answer both) := by
  have left := toggle h (fun a _ => a)
  have right := toggle h (fun _ b => b)
  have pad := constant c [false,false,false,false,false,false]
  have top := (constant c [false,false]).concat
    (left.concat (constant c [false,false,false,false,false,false,false,false]))
  cases both
  · exact ⟨left.concat pad,top.concat (constant c [])⟩
  · exact ⟨left.concat (right.concat (constant c [false,false,false,false])),
      top.concat (right.concat pad)⟩

private theorem repeated {f : Bool → Bool → Bool → Word} {both : Bool}
    (h : Uniform c (f both)) (n i j : Nat) :
    (c.code (message f both n i)).length=(c.code (message f both n j)).length ∧
    (c.code (message f both n i)=c.code (message f both n j) →
      message f both n i=message f both n j) := by
  induction n generalizing i j with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨l,e⟩ := h (decide (i%2=1)) (decide (i%4≥2)) (decide (j%2=1)) (decide (j%4≥2))
    obtain ⟨r,k⟩ := ih (i/radix both) (j/radix both)
    simp only [message,Layout.join,List.length_append]
    refine ⟨by rw [l,r],?_⟩
    intro p
    obtain ⟨s,t⟩ := List.append_inj p l
    rw [e s,k t]

theorem Layout.questions (h : c.distinct) (both : Bool) (n i j : Nat) :
    (c.code (ask both n i)).length=(c.code (ask both n j)).length ∧
    (c.code (ask both n i)=c.code (ask both n j) → ask both n i=ask both n j) :=
  repeated (group h both).1 n i j

theorem Layout.answers (h : c.distinct) (both : Bool) (n i j : Nat) :
    (c.code (reply both n i)).length=(c.code (reply both n j)).length ∧
    (c.code (reply both n i)=c.code (reply both n j) → reply both n i=reply both n j) :=
  repeated (group h both).2 n i j

end Rule30.ForwardLoom.Bobbin.Fifo.Block
