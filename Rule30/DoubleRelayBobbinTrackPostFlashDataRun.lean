import Rule30.DoubleRelayBobbinTrackPostFlashDataSource
import Rule30.DoubleRelayBobbinTrackPostFlashDataTable

/-! Synchronize on the first two consecutive lows. Read both generated
symbols on the same column after two fixed waits. The datum at command 5
has inverted polarity at the moving tap and positive polarity on return. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
open Rotor.Front.Pair.Compass.Queue
set_option Elab.async false

def pair (c : Nat → Bool) (t : Nat) := c t=false ∧ c (t+1)=false
def sync (c : Nat → Bool) (t : Nat) := pair c t ∧ ∀u<t,¬pair c u

/-- t indexes the opening low of the first double zero. -/
def sample (c : Nat → Bool) (t : Nat) := (c (t+1+1298),c (t+1+2774))

variable (a b e f : Bool)

def column (t : Nat) := trial a b e f t 2

theorem anchor : sync (column a b e f) 27 := by
  have g := geometry a b
  have q (u : Nat) (w : u≤27) :
      pair (column a b e f) u ↔ Flare.Column.pair (board a b) u := by
    simp only [pair,column,trial,if_pos (show u<tickA a b by omega),
      if_pos (show u+1<tickA a b by omega),Flare.Column.pair]
  have h := (reference a b).2
  exact ⟨(q 27 (Nat.le_refl _)).mpr h.1,fun u l p =>
    h.2 u l ((q u (Nat.le_of_lt l)).mp p)⟩

theorem outputs :
    column a b e f 1326=xor a e ∧ column a b e f 2802=xor b f := by
  have g := geometry a b
  rw [column,column,View.measured _ _ _ _ 1326 (by omega) (by decide),
      View.measured _ _ _ _ 2802 (by omega) (by decide)]
  exact View.table a b e f

theorem recovery {t : Nat} (h : sync (column a b e f) t) :
    sample (column a b e f) t=(xor a e,xor b f) := by
  have g := anchor a b e f
  have q : t=27 := by
    rcases Nat.lt_trichotomy t 27 with l|l|l
    · exact False.elim (g.2 t l h.1)
    · exact l
    exact False.elim (h.2 _ l g.1)
  rw [q]
  exact Prod.ext (outputs a b e f).1 (outputs a b e f).2

/-- On all sixteen movies the pair depends only on the two actual
generated cells after any selected edits. -/
theorem physical {t : Nat} (h : sync (column a b e f) t) :
    sample (column a b e f) t=
      (trial a b e f (tickA a b) (siteA a b), !trial a b e f (tickB a b) (siteB a b)) := by
  rw [recovery _ _ _ _ h,(actual a b e f).1,(actual a b e f).2]
  cases b <;> cases f <;> rfl

theorem autonomous :
    let c := fun t => run (board a b) t 2
    (∃u,sync c u) ∧ (∀u,sync c u → sample c u=(a,b)) := by
  have q : (fun t => run (board a b) t 2)=column a b false false := by
    funext t
    rw [column,ordinary]
  dsimp only
  rw [q]
  refine ⟨⟨_,anchor ..⟩,?_⟩
  intro t h
  rw [recovery _ _ _ _ h,Bool.xor_false,Bool.xor_false]

/-- This also identifies the unedited symbols as the two children
reread by the Binary parser, after the four original symbols are gone. -/
theorem delivered :
    let c := fun t => run (board a b) t 2
    let out := sample c 27
    sync c 27 ∧ tape a b 4=[out.1,out.2] ∧ (tape a b 5).head?=some out.2 := by
  have q : (fun t => run (board a b) t 2)=column a b false false := by
    funext t
    rw [column,ordinary]
  dsimp only
  rw [q,recovery a b false false (anchor ..),Bool.xor_false,Bool.xor_false,
      (generated a b).2.1,(generated a b).2.2]
  exact ⟨anchor ..,rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
