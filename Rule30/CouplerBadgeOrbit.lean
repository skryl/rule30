import Rule30.CouplerBadgeSlot

/-! At any two ages a rightmost difference within one clock
is a tap. The chosen site cannot be such a difference. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false

theorem changes (c : Clock) (a b : Nat) {i : Int}
    (g : Rightmost (c.row a) (c.row b) i) : ∃k,c.tap k=i := by
  have enough (t u : Nat) (l : u<t) (v : Rightmost (c.row t) (c.row u) i) :
      ∃k,c.tap k=i := by
    obtain ⟨h,k,p,e⟩ := oddPart (show 0<t-u by omega)
    rw [Nat.mul_comm] at p
    rw [show t=u+2^k*h by omega] at v
    refine ⟨k,Rightmost.unique ?_ v⟩
    exact ⟨by rw [c.stride,decide_eq_true e,Bool.xor_true];simp,c.periodic u k h⟩
  rcases Nat.lt_trichotomy a b with l|rfl|l
  · exact enough b a l ⟨Ne.symm g.1,fun j e => (g.2 j e).symm⟩
  · exact False.elim (g.1 rfl)
  exact enough a b l g

def same (x y : Row) (m : Nat) := ∀i : Int, -↑m≤i → x i=y i

def Holds (x : Row) (s : Word) := same x (top s) s.length

variable {x y : Row} {s : Word} {a b m : Nat}

theorem same.symm (g : same x y m) : same y x m := fun j l => (g j l).symm

theorem same.next (g : same x y m) (t : Nat) : same (frame x t) (frame y t) m :=
  Ruler.same g t

theorem same.shrink (g : same x y m) {k : Nat} (l : k≤m) : same x y k :=
  fun i h => g i (by omega)

theorem separate (h : 1≤s.length) (l : same x (top s) (index s))
    (r : Rightmost y (top s) (-↑(index s))) :
    ¬same (frame x a) (frame y b) (index s) := by
  intro e
  have f := Ruler.front r b
  have k : Rightmost (frame (top s) a) (frame (top s) b) (-↑(index s)) := by
    constructor
    · rw [←l.next a _ (Int.le_refl _),e _ (Int.le_refl _)]
      exact f.1
    intro i j
    rw [←l.next a _ (by omega),e _ (by omega),f.2 _ j]
  have d : ∀n,(crest s).row n=frame (top s) n := by
    intro n
    rw [Clock.row,show (crest s).P=1 from rfl,Nat.one_mul]
    rfl
  rw [←d,←d] at k
  obtain ⟨j,z⟩ := changes _ _ _ k
  exact free s h j z

end Rule30.Coupler.Badge
