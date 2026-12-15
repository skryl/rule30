import Rule30.CompassQueueFlareSpanFeed

/-! One prepared strip works for both ordinary inputs. With
no extra operations it rejects the delayed response forever.
Any list of the existing register commands can be inserted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span.Feed
open ForwardLoom.Switch (Tape)
open Prefix (alarm)
open Fast (Top)
open Center.Reverse (word)
open Ruler (frame)

def delay (v : Tape) := ForwardLoom.Feed.deadline v.length 7633 7633
def coord (v : Tape) (i : Int) := i+143*↑(ForwardLoom.Feed.shifts v.length 7633)
def arrange (v : Tape) (b : Bool) := ForwardLoom.Feed.board v 7633 7633 (seed b)
def edit (v : Tape) := Copy.flip (run (arrange v true) 786) (coord v 831)
def start (v : Tape) : Int := 8-143*(↑(delay v)+1)-116

variable (v : Tape) (b : Bool)

theorem time : delay v=5434*v.length+537877 := by
  dsimp [delay,ForwardLoom.Feed.deadline,ForwardLoom.Feed.distance,ForwardLoom.Feed.stretch,
    ForwardLoom.Switch.coast]
  omega

theorem agrees : seed b=Span.board 2 b := by
  funext i
  by_cases g : i<8
  · rw [seed,if_pos g,Span.board,Rounds.base _ _ _ (by unfold site;omega)]
    exact Flare.same (by unfold Late.phase site;omega)
  by_cases h : i<35
  · rw [Span.board,Rounds.base _ _ _ (by unfold site;omega),seed,if_neg g]
    let j : Fin 27 := ⟨(i-8).toNat,by omega⟩
    have q : ∀ j : Fin 27,(packet b).testBit j.val=bit (20+↑j.val) := by
      cases b <;> decide +kernel
    rw [show (i-8).toNat=j.val from rfl,q]
    exact Flare.same (by dsimp [site,j];omega)
  have q := (source b).high.higher 27 (i-35).toNat
  rw [show (8:Int)+↑(27:Nat)+↑(i-35).toNat=i by omega,
    show packet b>>>27=fuel b by cases b <;> decide] at q
  have z := top 2 b (i-35).toNat
  rw [show site 2+↑(i-35).toNat=i by unfold site;omega] at z
  exact q.trans z.symm

theorem ahead {t : Nat} (e : t≤7633) (i : Int) (l : 8≤i) :
    run (arrange v b) t (coord v i)=run (Span.board 2 b) t i := by
  rw [arrange,ForwardLoom.Feed.during v (by omega) (ready b) e,coord,ForwardLoom.Feed.board,
    ForwardLoom.Toggle.join,if_neg (by dsimp [ForwardLoom.Toggle.ray];omega),
    ForwardLoom.Feed.interior,ForwardLoom.Switch.fuse,
    if_neg (by dsimp [ForwardLoom.Feed.cut,ForwardLoom.Toggle.atSite,site];omega),
    ForwardLoom.Toggle.east,Int.add_sub_cancel,agrees]

theorem common :
    Copy.flip (arrange v false) (coord v 56)=arrange v true := by
  rw [arrange,coord]
  have h := ForwardLoom.Feed.edited v (by decide : 7633≤7633) (ready false)
    (by decide : 0≤7633) 56 (by decide)
  rw [run,run,single,Nat.sub_zero] at h
  exact h

theorem wall : Base (arrange v b) (start v) 47 := by
  intro i hi
  have a : i<8-143*(↑(ForwardLoom.Feed.deadline v.length 7633 7633)+1) := by
    dsimp [start,delay] at hi;omega
  rw [arrange,ForwardLoom.Feed.board,ForwardLoom.Toggle.join,
    if_pos (by dsimp [ForwardLoom.Toggle.ray];omega),
    ForwardLoom.Toggle.below _ _ (by omega),ForwardLoom.Toggle.plain]
  apply Flare.same
  dsimp [start,delay,ForwardLoom.Feed.deadline,ForwardLoom.Feed.distance,
    ForwardLoom.Feed.stretch,ForwardLoom.Switch.coast]
  omega

theorem verdict :
    alarm.eventually (arrange v b) ↔
      v.foldl ForwardLoom.Switch.act (ForwardLoom.Feed.state b)=.first :=
  ForwardLoom.Feed.exact v (by decide) (ready b)

theorem alternative :
    alarm.eventually (edit v) ↔
      v.foldl ForwardLoom.Switch.act (ForwardLoom.Feed.state false)=.first := by
  rw [edit,arrange,coord,ForwardLoom.Feed.edited v (by decide) (ready true)
    (by decide : 786≤7633) _ (by decide)]
  exact ForwardLoom.Feed.exact v (by decide) erased

theorem suppressed : alarm.eventually (edit v) ↔ alarm.eventually (arrange v false) := by
  rw [alternative,verdict]

theorem received : first (arrange [] true) 537893 :=
  (ForwardLoom.Feed.schedule [] (by decide : 7633≤7633) (ready true)).1 rfl

theorem silent : ∀ t,¬alarm.fires (run (arrange [] false) t) := by
  intro t g
  have u := (verdict [] false).mp ⟨t,g⟩
  cases u

theorem cancelled : ∀ t,¬alarm.fires (run (edit []) t) := by
  intro t g
  obtain ⟨s,h⟩ := (suppressed []).mp ⟨t,g⟩
  exact silent s h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span.Feed
