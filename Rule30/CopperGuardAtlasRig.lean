import Rule30.CopperGuardAtlasController

/-!
The fixed eight-rule table evaluates the lookup by expansion
and thinning. An independent four-state program evaluates the
same predicate by literal tests. The two agree at a real
generated command and at a later moving contact on one orbit.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

variable (f : Word → Bool) (x : Word)

theorem enough :
    2*GuardDuet.span (code f x).length+34≤index x := by
  let h := height x.length
  have v : GuardTrack.rank h 1<GuardTrack.last h :=
    GuardTrack.ordered h (show 1<h+1 by unfold h height;omega)
  have e : GuardTrack.rank h 1=20*size h+8 := by
    simp [GuardTrack.rank,GuardTrack.offset]
  have k : x.length+1≤2^x.length := Nat.lt_two_pow_self
  have g := Nat.mul_le_mul_left (2^x.length) k
  rw [e,size,show 2^h=1024*(2^x.length*2^x.length) from heightBound _] at v
  unfold h at v
  have p := Nat.mul_pos (Nat.two_pow_pos x.length) (Nat.two_pow_pos x.length)
  rw [physicalLength,index]
  unfold GuardDuet.span Watched.Control.Motion.Duet.Sync.ticks
  omega

def board : Board where
  program := source P
  fs := code f x
  seed := 0
  flip := false
  index := index x
  width := GuardTrack.capacity P
  k := 0
  room := enough f x

def bootTape := input (raw f x)
def date := (board f x).commandAt (bootTape f x)

theorem values :
    (board f x).good=f x ∧ (board f x).target=f x ∧ (board f x).bad=(!f x) := by
  have e : (board f x).good=f x := correct _ _
  rw [Board.target,Board.bad,e,show (board f x).flip=false from rfl]
  simp

theorem matched : (board f x).Matches (bootTape f x) := by
  obtain ⟨z,m⟩ := head f x
  have g := (limits f x).1
  refine ⟨?_,⟨z,?_⟩,width _ _⟩
  · change live _ _ (index x+1)
    exact fun j v => ongoing f x j (by omega)
  rw [(values f x).2.1]
  exact m

theorem early (q : f x=true) : date f x (endAt f x)<(board f x).opening := by
  obtain ⟨a,e⟩ := empty f x q
  apply GuardTrack.before _ _ _ a
  change Queue.Binary.age _ (actual f x _).tape≤2^(index x+GuardTrack.capacity P)
  rw [e,Queue.Binary.age]
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) (limits f x).2)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_left _ (by decide)

theorem witness : (board f x).Witness (bootTape f x) := by
  refine ⟨matched f x,?_,?_⟩
  · intro i z
    rw [(values f x).1]
    exact (accepts f x).mp ⟨i,z⟩
  intro z
  rw [(values f x).1] at z
  obtain ⟨u,g⟩ := empty f x z
  exact ⟨_,u,g,Nat.lt_trans (early _ _ z) (GuardTrack.after _)⟩

theorem first : date f x 0<date f x (index x) := by
  have l : 0<index x := by have := enough f x;omega
  exact (matched f x).ordered _ _ l (show index x≤index x+1 by omega)

theorem ahead : date f x (index x)<(board f x).opening := by
  have e : date f x (index x)=(board f x).tick (bootTape f x) := (matched f x).launch
  rw [e]
  exact (matched f x).follow

end Rule30.Copper.GuardAtlas
