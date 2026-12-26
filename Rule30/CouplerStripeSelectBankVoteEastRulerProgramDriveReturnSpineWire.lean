import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineOne

/-! A succinct word for arbitrary adaptive literal lists.
Each extension adds exactly one literal and a zero run.
The only position calculation is the proved scanner on
the preceding partial seed. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


open Succinct (Word blank_read)

def decode (v : Succinct.Seed) := v.row Succinct.blank Succinct.blank
def first : Succinct.Seed := ⟨0,.lit [true]⟩
def gap (v : Succinct.Seed) (o : Int) := (v.start-o-1).toNat

def prepend (v : Succinct.Seed) (o : Int) (b : Bool) : Succinct.Seed :=
  ⟨o,.join (.lit [b]) (.join (.zeros (gap v o)) v.body)⟩

theorem firstRow : decode first=one := by
  funext i
  by_cases l : i<0
  · rw [decode,Succinct.Seed.row,if_pos (show i<first.start from l),blank_read,
      one,decide_eq_false (by omega)]
  by_cases q : i=0
  · rw [q];rfl
  rw [decode,Succinct.Seed.row,if_neg (show ¬i<first.start from l),
    if_neg (by simp [first,Word.width];omega),blank_read,one,decide_eq_false q]

theorem atSite (v : Succinct.Seed) {i : Int} (l : v.start≤i) :
    decode v i=v.body.bit (i-v.start).toNat := by
  have z := v.tail Succinct.blank (i-v.start).toNat
  rw [show v.start+↑(i-v.start).toNat=i by omega] at z
  exact z

theorem prepended (v : Succinct.Seed) {o : Int} (l : o<v.start) (b : Bool) :
    decode (prepend v o b)=plant (decode v) o b := by
  funext i
  by_cases u : i<o
  · rw [plant,if_neg (by omega),decode,decode,Succinct.Seed.row,Succinct.Seed.row,
      if_pos (show i<(prepend v o b).start from u),if_pos (by omega),blank_read,blank_read]
  rw [atSite _ (show (prepend v o b).start≤i from Int.le_of_not_gt u),plant]
  by_cases q : i=o
  · rw [if_pos q,show (i-(prepend v o b).start).toNat=0 by
      simp only [prepend];omega]
    rfl
  rw [if_neg q]
  simp only [prepend,Word.bit,Word.lookup,Word.width,Word.zeros,List.length_cons,List.length_nil,
    gap,if_neg (show ¬(i-o).toNat<0+1 by omega)]
  by_cases k : i<v.start
  · rw [if_pos (by omega),Nat.mod_one,decode,Succinct.Seed.row,if_pos k,blank_read]
    split <;> rfl
  rw [if_neg (by omega),atSite v (by omega),
    show (i-o).toNat-(0+1)-(v.start-o-1).toNat*(0+1)=(i-v.start).toNat by omega]
  rfl

def build (p : Frame) (v : Succinct.Seed) (k : Nat) : List Bool → Succinct.Seed
  | [] => v
  | b::bs =>
    build (put p 0 64 k b) (prepend v (p.pos 0 64 k) b) (k+1) bs

def seed (k : Nat) (bs : List Bool) := build root first k bs

structure Aligned (p : Frame) (v : Succinct.Seed) (k : Nat) : Prop where
  valid : Valid p 0 64
  identical : decode v=p.row
  ahead : p.pos 0 64 k<v.start
  bound : v.start≤p.left
  nonpos : v.start≤0

variable {p : Frame} {k : Nat} {v : Succinct.Seed}

theorem initialSeed (k : Nat) : Aligned root first k :=
  ⟨fixed,firstRow,available k,Int.le_refl _,Int.le_refl _⟩

theorem Aligned.fresh (h : Aligned p v k) : Fresh p 0 64 k :=
  Int.lt_of_lt_of_le h.ahead h.bound

theorem Aligned.advance (h : Aligned p v k) (b : Bool) :
    Aligned (put p 0 64 k b) (prepend v (p.pos 0 64 k) b) (k+1) := by
  have z := h.valid.putValid h.fresh b
  have q := z.order (show k<k+1 by omega)
  rw [h.valid.prefix h.fresh b (Nat.le_refl _)] at q
  refine ⟨z,?_,q,?_,Int.le_of_lt (Int.lt_of_lt_of_le h.ahead h.nonpos)⟩
  · rw [prepended v h.ahead,h.identical];rfl
  have f := h.fresh
  unfold Fresh at f
  simp only [prepend,put]
  split <;> omega

theorem Aligned.built (h : Aligned p v k) (bs : List Bool) :
    Aligned (load p 0 64 k bs) (build p v k bs) (k+bs.length) := by
  induction bs generalizing p v k with
  | nil => exact h
  | cons b bs ih =>
    rw [load,build,show k+(b::bs).length=k+1+bs.length by simp;omega]
    exact ih (h.advance b)

theorem implemented (k : Nat) (bs : List Bool) :
    decode (seed k bs)=(tape k bs).row := ((initialSeed k).built bs).identical

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
