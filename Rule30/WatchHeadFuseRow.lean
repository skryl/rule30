import Rule30.WatchHeadFuse

/-!
Tiles are numbered from right to left. The four finite cone checks
apply simultaneously at every tile, even for an arbitrary infinite
sequence of input pairs.
-/
namespace Rule30.HeadFuse
open Packet Plan.Packed Ruler
open Quad.Glider (after)

abbrev Track := Int → Pair
def base (i : Int) := -223-240*i
def ray (i : Int) := -15-240*i
def slot (j : Int) := (16-j)/240
def index (j : Int) := ((j+223)%240).toNat
def row (p : Track) : Row := fun j => (tile (p (slot j))).testBit (index j)

theorem split (j : Int) : j=base (slot j)+↑(index j) := by unfold base slot index;omega
theorem indexBound (j : Int) : index j<240 := by unfold index;omega
theorem atRay (i : Int) : ray i=base i+208 := by unfold ray base;omega

theorem has (p : Track) (i : Int) : Has (row p) (base i) 240 (tile (p i)) := by
  intro k h
  rw [row,show slot (base i+↑k)=i by unfold slot base;omega,
    show index (base i+↑k)=k by unfold index base;omega]

theorem cone (p : Track) (i : Int) : Has (row p) (base i) 410 (seed (p i)) := by
  have w := (has p (i-1)).replace (by decide : 170≤240) (initial _).1
  rw [show base (i-1)=base i+↑(240:Nat) by unfold base;omega] at w
  exact (has p i).append w

theorem full (p : Track) (i : Int) : Has (frame (row p) 15) (base i) 240 (changed (p i)) :=
  (after (cone p i) 15 (m:=240) (by decide)).replace (Nat.le_refl _) (partialReturn _)

theorem highCells (p : Track) (i : Int) : ∀ k : Nat,209≤k → k<240 →
    frame (row p) 15 (base i+↑k)=row p (base i+↑k) := by
  intro k l u
  have e := congrArg (fun z : Nat => z.testBit (k-209))
    (beq_iff_eq.mp (release (p i)).2.1)
  rw [←full _ _ _ u,←has _ _ _ u]
  simpa [Nat.testBit_and,Nat.testBit_shiftRight,show k-209<31 by omega,
    show 209+(k-209)=k by omega] using e

theorem stored (p : Track) (i : Int) :
    row p (ray i)=true ∧ frame (row p) 15 (ray i)=(!(p i).high) := by
  rw [atRay]
  exact ⟨(has p i 208 (by decide)).symm.trans (initial _).2.1,
    (full p i 208 (by decide)).symm.trans (release _).1⟩

theorem reads (p : Track) (i : Int) :
    let r := ray i
    let x := frame (row p) 1
    x r=false ∧ x (r+1)=(!(p i).u) ∧ x (r+2)=(p i).d := by
  have h := after (cone p i) 1 (m:=240) (by decide)
  have e := operands (p i)
  dsimp only
  rw [atRay,show base i+208+1=base i+209 by omega,
    show base i+208+2=base i+210 by omega]
  exact ⟨(h 208 (by decide)).symm.trans e.1,
    (h 209 (by decide)).symm.trans e.2.1,(h 210 (by decide)).symm.trans e.2.2⟩

theorem gate (p : Track) (i : Int) :
    frame (row p) 2 (ray i)=((!(p i).u) || (p i).d) := by
  have e := reads p i
  rw [show 2=1+1 by decide,add]
  change step (frame (row p) 1) (ray i+1)=_
  rw [step,Int.add_sub_cancel,show ray i+1+1=ray i+2 by omega,e.1,e.2.1,e.2.2]
  simp [localRule]

theorem clean (p : Track) (t : Nat) (l : t<15) (j : Int) :
    ¬Has (frame (row p) t) j 14 marker := by
  intro h
  have a := after (cone p (slot j)) t (m:=254) (by omega)
  have b := indexBound j
  have m := matched marker (evolve (seed (p (slot j))) t) 14 (index j) b
    (fun k r => by
      rw [a _ (by omega),h _ r,
        show base (slot j)+↑(index j+k:Nat)=j+↑k by have := split j;omega])
  rw [blank (p (slot j)) ⟨t,l⟩] at m
  simp at m

theorem trip (p : Track) (i : Int) (a : (p i).high=true) :
    Has (frame (row p) 15) (ray i) 14 marker := by
  have h : Has (frame (row p) 15) (ray i) 14 (changed (p i) >>> 208) := by
    intro k l
    rw [Nat.testBit_shiftRight,full _ _ _ (by omega),atRay,
      show base i+↑(208+k:Nat)=base i+208+↑k by omega]
  exact h.replace (Nat.le_refl _) ((release (p i)).2.2 a)

end Rule30.HeadFuse
