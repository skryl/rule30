import Rule30.DoubleRelayBobbinTrackPostBellBatch

/-! The pointwise limit, its independent physical input history,
and one external moving clock valid on the entire limit row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open TrackTriplet (stream)
open HiddenTile.Ivy.Fifo (Word)
open TrackUniform (gate)
set_option Elab.async false

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def row : Row := fun j => (part h (-j).toNat).x j

theorem fixed (n : Nat) (j : Int) (l : j≥west (index P w n)) :
    (part h n).x j=row h j := by
  rcases Nat.le_total n (-j).toNat with a | a
  · exact (frozen h a).2 j l
  apply Eq.symm
  apply (frozen h a).2
  have e := (position (offset P w+(-j).toNat)).1
  have d : rank (offset P w+(-j).toNat)<stop (offset P w+(-j).toNat) :=
    (limits _ _ (Nat.le_refl _)).1
  unfold west index;omega

theorem literal : Resume.Header P w (row h) :=
  fun j l => (part h (-j).toNat).data j l

theorem delivered (n : Nat) :
    Report (stamp h n) (row h) (index P w n)
      (Resume.prior P w (rank (index P w n))) (stream P w (rank (index P w n))) :=
  (observed h n).survives (fixed h n)

theorem retained (n : Nat) (j : Int)
    (l : (before h n).clock.tap (3*rank (index P w n)+1)≤j) :
    (before h n).clock.x j=row h j :=
  (holds h n j l).trans (fixed h n j (Int.le_trans (under h n).2 l))

theorem fresh (n : Nat) :
    Ruler.frame (row h) ((gate P w).P*2^n) ((before h n).clock.tap n)≠
      row h ((before h n).clock.tap n) := by
  have a := (position (offset P w+n)).1
  have e : n<3*rank (index P w n)+1 := by unfold index;omega
  have l := Int.le_of_lt ((before h n).clock.decreasing e)
  intro f
  apply ((before h n).clock.change n).1
  exact (Ruler.same (retained h n) _ _ l).trans (f.trans (retained h n _ l).symm)

def clock : Clock where
  x := row h
  P := (gate P w).P
  d := 38
  E := 0
  H := Resume.header (literal h)
  B n := (before h n).clock.distance n
  L n := fresh h n

theorem actual (n : Nat) : stamp h n=order (clock h) P w (rank (index P w n)) :=
  same h _ _ rfl rfl (retained h n)

theorem histories (n : Nat) :
    Post.finite (part h n).x ((stamp h n).landing+17036) ∧
    (∀t≤stop (index P w n),∀j : Int,-884≤j → run (part h n).x t j=run (row h) t j) ∧
    ∀m≤n,Report (stamp h m) (part h n).x (index P w m)
      (Resume.prior P w (rank (index P w m))) (stream P w (rank (index P w m))) := by
  exact ⟨finite h n,fun t l j u => transfer (fixed h n) _ _ (by unfold west;omega),
    fun m l => (observed h m).survives (frozen h l).2⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell
