import Rule30.PentaNeedleContacts

/-! The ranks of the first and second append are selected by actual
head readings. The second append consumes a first-generation one. -/
namespace Rule30.Penta.Needle.One
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def atCommand (b : Bool) := walk program (scene b) 2
def block (b : Bool) (k : Nat) := write program (scene b) k (atCommand b k)

theorem issued (b : Bool) (k : Nat) (l : k<4) :
    block b k=if k=b.toNat then input b else if k=2+b.toNat then [b] else [] := by
  have h := produced b ⟨k,by omega⟩
  refine Eq.trans h ?_
  rcases k with _|_|_|_|k <;> cases b <;> first | rfl | omega

theorem firstWrite (b : Bool) :
    let k := b.toNat
    (atCommand b k).extent=2 ∧ block b k=input b ∧ tape b 2=block b k ∧
    scene b (due k 4) 2=true ∧ scene b (due k 4) 3=b := by
  dsimp only
  have f : b.toNat<4 := by cases b <;> decide
  have g : atCommand b b.toNat=calendar b b.toNat := date b ⟨_,by cases b <;> decide⟩
  have h : Counts (scene b) 4 := smaller (clock b) (by decide)
  have m : scene b 0 2=true := present b 2
  have n : scene b 0 3=b := present b 3
  rw [g,issued b _ f,if_pos rfl,(generations b).1,masks h 2 (by decide),
    masks h 3 (by decide),m,n]
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem secondWrite (b : Bool) :
    let k := 2+b.toNat
    (atCommand b k).extent=4 ∧ block b k=[b] ∧ tape b 4=block b k ∧
    head (scene b) k (atCommand b k)=true ∧ scene b (due k 5) 4=(!b) := by
  dsimp only
  have f : 2+b.toNat<4 := by cases b <;> decide
  have g : atCommand b (2+b.toNat)=calendar b (2+b.toNat) := date b ⟨_,by cases b <;> decide⟩
  have h : head (scene b) (2+b.toNat) (atCommand b (2+b.toNat))=
      (tape b (2+b.toNat)).head?.getD false := heads b ⟨_,by cases b <;> decide⟩
  have m : scene b 0 4=(!b) := present b 4
  rw [h,g,issued b _ f,if_neg (by omega),if_pos rfl,(generations b).2.1,
    masks (clock b) 4 (by decide),m]
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Rule30.Penta.Needle.One
