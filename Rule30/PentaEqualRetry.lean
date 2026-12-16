import Rule30.PentaEqualClock
import Rule30.PentaEqualRetryCompute
import Rule30.FlareEchoFilm
import Rule30.TideEchoLane

/-! A true generated high and its first natural recurrence can reach
one stationary receiver. Preserve either the western wake or the later
ray and recover the same verdict. Erase both to reverse it. -/
namespace Rule30.Penta.Equal.Retry
open Rotor.Front.Pair.Compass
open Queue.Flare
open Bridge (q stepSize)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 400000
variable {x y w b : Bool}
open Pin.Passage (Verdict pair)
open DoubleRelay.Bobbin.Track

/-- The empty branch gets no cut. Its unused split point simply
partitions the ordinary numerical calculation into two pieces. -/
def issue (x y : Bool) := if x || y then epoch x y 2 else 2776
def sourceSite (x y : Bool) := issue x y+17
def whereAt (x y : Bool) := (↑(sourceSite x y):Int)+Pin.shift 165904 6
def lag (x y : Bool) := TideKernel.Cursor.skip (issue x y+2048)

def trial (x y w b : Bool) := Echo.film (row x y) (issue x y) 2048 (whereAt x y) w b
def truth (x y w b : Bool) := if w || b then (x==y) else (x != y)

theorem point (h : (x || y)=true) :
    issue x y=epoch x y 2 ∧ whereAt x y=position x y 2+shift := by
  rw [whereAt,sourceSite,issue,if_pos h,position,geometry.2.1,geometry.2.2.1,
    show dist 2=27 by decide]
  exact ⟨rfl,by omega⟩

theorem repeats (h : (x || y)=true) (n : Nat) :
    run (row x y) (issue x y+2048*n) (whereAt x y+↑(2048*n:Nat))=true := by
  rw [(point h).1,(point h).2]
  exact issued h n

theorem ready (x y : Bool) :
    Echo.Slot 165904 (issue x y) 2048 (lag x y) (sourceSite x y) := by
  constructor
  · exact openAt
  all_goals cases x <;> cases y <;> decide +kernel

theorem readings (x y w b : Bool) (l : (x || y)=true ∨ (w=true ∧ b=true)) :
    TideKernel.Echo.result (bits x y <<< 2) (issue x y) (sourceSite x y) 165904 w b=
      truth x y w b := by
  cases x <;> cases y
  · obtain h|⟨rfl,rfl⟩ := l
    · contradiction
    exact empty.both
  · cases w <;> cases b
    · exact right.neither
    · exact right.second
    · exact right.first
    exact right.both
  · cases w <;> cases b
    · exact left.neither
    · exact left.second
    · exact left.first
    exact left.both
  · cases w <;> cases b
    · exact pair.neither
    · exact pair.second
    · exact pair.first
    exact pair.both

theorem report (x y w b : Bool) (l : (x || y)=true ∨ (w=true ∧ b=true)) :
    Verdict (trial x y w b) (truth x y w b) 10784175 := by
  have h := (ready x y).verdict (data x y) w b
  have e := Match.Tide.echoResult (data x y) (lane x y) w b
    (a:=sourceSite x y) (ready x y) (by decide)
  dsimp only [TideKernel.Echo.period] at e
  rw [readings x y w b l] at e
  unfold lag at h
  rw [e,geometry.2.2.2] at h
  exact h

theorem ordinary (x y : Bool) : Verdict (fun n => run (row x y) n 2) (x==y) 10784175 := by
  have g := report x y true true (.inr ⟨rfl,rfl⟩)
  rw [trial,Echo.unedited] at g
  exact g

theorem delivered (h : (x || y)=true) (d : (w || b)=true) :
    (∃n,pair (trial x y w b) n) ↔ Halts CTS.next CTS.halted (initial x y) := by
  rw [(report x y w b (.inl h)).detects,equal,truth,if_pos d]
  simp

theorem bothLost (h : (x || y)=true) :
    (∃n,pair (trial x y false false) n) ↔ ¬Halts CTS.next CTS.halted (initial x y) := by
  rw [(report x y false false (.inl h)).detects,equal]
  simp [truth]

theorem redundant (h : (x || y)=true) :
    Verdict (trial x y true true) (x==y) 10784175 ∧
    Verdict (trial x y true false) (x==y) 10784175 ∧
    Verdict (trial x y false true) (x==y) 10784175 ∧
    Verdict (trial x y false false) (x != y) 10784175 :=
  ⟨report _ _ _ _ (.inl h),report _ _ _ _ (.inl h),
    report _ _ _ _ (.inl h),report _ _ _ _ (.inl h)⟩

end Rule30.Penta.Equal.Retry
