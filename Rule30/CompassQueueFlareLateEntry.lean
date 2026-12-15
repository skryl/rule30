import Rule30.CompassQueueFlareLateParse

/-! With no switch instructions, place the packet directly at the
receiver. The western preparation then lasts only 483 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
open ForwardLoom
open ForwardLoom.Switch (Tape)
open Prefix (alarm)

variable (v : Tape) {u t : Nat} {x : Row} {s : ForwardLoom.Switch.State}

def arrange (u : Nat) (x : Row) :=
  if v.isEmpty then Toggle.join x u else Feed.board v 483 u x

def coord (i : Int) := i+143*↑(if v.isEmpty then 0 else Feed.shifts v.length 483)
def left := if v.isEmpty then (8-143*109 : Int) else Late.left v

theorem ahead : left v≤coord v 71 := by
  unfold left Late.left coord
  split <;> omega

theorem entry (p : u≤483) (h : Feed.Ready x u s) :
    alarm.eventually (arrange v u x) ↔ v.foldl Switch.act s=.first := by
  cases v with
  | cons op w => exact Feed.exact _ p h
  | nil =>
    change alarm.eventually (Toggle.join x u) ↔ s=.first
    rw [Prefix.hears]
    have a := h.2.receive
    by_cases b : s=.first
    · have g : first (Toggle.join x u) (u+16) := by
        apply first.shift _ (Toggle.deliver h.1).2
        rw [(Toggle.deliver h.1).1]
        exact a.1 b
      exact iff_of_true g.rings b
    exact iff_of_false (Toggle.delivered h.1 (a.2 b)) b

theorem during (h : Feed.Ready x 483 s) (e : t≤483) :
    run (arrange v 483 x) t=arrange v (483-t) (run x t) := by
  cases v with
  | cons op w => exact Feed.during _ (by omega) h e
  | nil => exact Toggle.countdown e (fun i l => h.1 i (by omega))

theorem replace (h : Feed.Ready x 483 s) (e : t≤483) (i : Int) (a : 8≤i) :
    Copy.flip (run (arrange v 483 x) t) (coord v i)=
      arrange v (483-t) (Copy.flip (run x t) i) := by
  cases v with
  | cons op w => exact Feed.edited _ (by omega) h e _ a
  | nil =>
    rw [during _ h e,show coord [] i=i by simp [coord]]
    change Copy.flip (Toggle.join _ _) i=Toggle.join _ _
    funext j
    simp only [Copy.flip,Toggle.join]
    split <;> split <;> first | rfl | dsimp [Toggle.ray] at *;omega

theorem lower (i : Int) (h : i<left v) :
    arrange v 483 x i=bit (20+(i-left v)) := by
  unfold left at h ⊢
  rw [arrange]
  by_cases e : v.isEmpty=true
  · rw [if_pos e] at h
    rw [if_pos e,if_pos e,Toggle.join,if_pos (by dsimp [Toggle.ray];omega),
      Toggle.below _ _ (by omega),Toggle.plain]
    apply same
    omega
  rw [if_neg e] at h
  have a : i<8-143*(↑(Feed.deadline v.length 483 483)+1) := h
  rw [if_neg e,if_neg e,←Late.plate v [] i h,Late.board,Feed.board,Feed.board,
    Toggle.join,Toggle.join,if_pos (by dsimp [Toggle.ray];omega),
    if_pos (by dsimp [Toggle.ray];omega)]

theorem higher (i : Nat) :
    arrange v 483 x (coord v 8+↑i)=x (8+↑i) := by
  rw [arrange,coord]
  by_cases e : v.isEmpty=true
  · rw [if_pos e,if_pos e,Toggle.join,if_neg (by dsimp [Toggle.ray];omega)]
    simp
  rw [if_neg e,if_neg e,Feed.board,Toggle.join,if_neg (by dsimp [Toggle.ray];omega),
    Feed.interior,ForwardLoom.Switch.fuse,
    if_neg (by dsimp [Feed.cut,Toggle.atSite,Flare.site];omega),Toggle.east]
  congr 1
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
