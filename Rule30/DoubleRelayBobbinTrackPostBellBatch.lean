import Rule30.DoubleRelayBobbinTrackPostBellBoard

/-! Each later installation preserves the entire earlier observed
history. Its updated calendar still has exactly the same ranks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell
open Resume (Board Record)
open TrackTriplet (stream)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def index (P w : Word) (n : Nat) := offset P w+n

def before : Nat → Board P w
  | 0 => Resume.initial P w
  | n+1 => install h (before n) (rank (index P w n))

def part (n : Nat) := before h (n+1)
def stamp (n : Nat) := order (before h n).clock P w (rank (index P w n))

theorem succ (P w : Word) (n : Nat) : index P w (n+1)=index P w n+1 := by
  unfold index;omega

theorem early (n : Nat) :
    (before h n).E≤rank (index P w n) ∧ (before h n).R=17036 := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,rfl⟩
  | succ n ih =>
    have a := room P w n
    have f := cost h (rank (index P w n)) (before h n) ih.1 ih.2 a.1 a.2.1
    have d := after (index P w n) (index P w n)
    have s := spacing (index P w n)
    change (stamp h n).landing≤rank (index P w (n+1)) ∧ _
    rw [succ]
    refine ⟨?_,rfl⟩
    unfold stamp
    unfold stop at s;omega

theorem finite (n : Nat) :
    Post.finite (part h n).x ((stamp h n).landing+17036) :=
  closed h _ _

theorem observed (n : Nat) :
    Report (stamp h n) (part h n).x (index P w n)
      (Resume.prior P w (rank (index P w n))) (stream P w (rank (index P w n))) :=
  exactAt h _ _ (early h n).1 (early h n).2 (room P w n).1 (room P w n).2.1

theorem under (n : Nat) :
    (stamp h n).date<stop (index P w n) ∧
    west (index P w n)≤(before h n).clock.tap (3*rank (index P w n)+1) := by
  have f := (observed h n).early
  have d := after (index P w n) (index P w n)
  have q := (stamp h n).before
  have a : (stamp h n).site=(before h n).clock.tap (3*rank (index P w n)+1)+
      ↑(stamp h n).date := shifted h _ _ rfl
  have s : 164≤(stamp h n).site := by unfold Record.site here;omega
  unfold west stop;omega

theorem holds (n : Nat) (j : Int)
    (l : (before h n).clock.tap (3*rank (index P w n)+1)≤j) :
    (before h n).x j=(part h n).x j :=
  (preserve h (before h n) _ _ l).symm

theorem later (n : Nat) :
    west (index P w (n+1))<west (index P w n) ∧
    ∀j≥west (index P w n),(part h n).x j=(part h (n+1)).x j := by
  have s := spacing (index P w n)
  have d := (limits (index P w n+1) _ (Nat.le_refl _)).1
  change rank (index P w n+1)<stop (index P w n+1) at d
  constructor
  · unfold west
    rw [succ];omega
  intro j l
  apply holds h (n+1)
  have f := Resume.depth (before h (n+1)).clock (3*rank (index P w (n+1))+1)
  rw [show (before h (n+1)).clock.d=38 from rfl] at f
  unfold west at l
  rw [succ] at f ⊢
  omega

theorem frozen {n m : Nat} (a : n≤m) :
    west (index P w m)≤west (index P w n) ∧
    ∀j≥west (index P w n),(part h n).x j=(part h m).x j := by
  induction a with
  | refl => exact ⟨Int.le_refl _,fun _ _ => rfl⟩
  | @step k _ ih =>
    have g := later h k
    exact ⟨Int.le_trans (Int.le_of_lt g.1) ih.1,
      fun j l => (ih.2 j l).trans (g.2 j (Int.le_trans ih.1 l))⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell
