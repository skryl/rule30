import Rule30.DoubleRelayBobbinTrackFlareEchoRecord
import Rule30.QuickLibrarySteerSwitchBellLatch

/-! The Bell register and its multi-intervention diagnostic on the
same western field. The monitored seven sites include every tick
before, between and after the effective instructions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho
open Rotor.Front.Pair.Compass.Queue.Flare
open Quick.Seven.Library.Steer
open Quick.Seven.Library.Steer.Switch
open Quick.Seven.Library.Steer.Switch.Bell (Board Action period origin horizon dest)
set_option Elab.async false

theorem pin {x : Row} {t : Nat} {a : Int} (f : Pin.Fits t a) (p : Pin.Port (run x t) a) :
    Verdict (run x) (run x t a) (t+2*a.toNat-2) :=
  ⟨fun b => record (f.ready p) (Pin.trigger f p b),
    fun b => silent (f.ready p) (Pin.shut f p b)⟩

def date (n : Nat) := period n+2*(Pin.place (period n)).toNat-2

theorem later (n : Nat) : date n=Pin.due (period n)+1 := by
  unfold date Pin.due Pin.place;omega

theorem program {x : Row} {v : List Op} {s : Bool} (h : Board x (origin v.length) v s) :
    Verdict (run x) (!eval v s) (date v.length) := by
  have p := Bell.port h
  rw [←p.2]
  exact pin (Pin.ready _) p.1

/-- Run each physical command on the row produced by its predecessor.
After the last intervention this is the ordinary unedited evolution. -/
def film : List Action → Row → Int → Nat → Row
  | [],x,_,t => run x t
  | a::v,x,j,t =>
    if t<81 then run (a.issue x j) t
    else film v (run (a.issue x j) 81) (j-30) (t-81)

theorem agrees (v : List Action) (x : Row) (j : Int) (t : Nat) :
    film v x j t 2=Bell.movie v x j t := by
  induction v generalizing x j t with
  | nil => rfl
  | cons a v ih =>
    rw [film,Bell.movie]
    split
    · rfl
    exact ih ..

/-- The auxiliary row in Bell's repair proof can be chosen to match
the whole observed half-line below site 13. -/
private theorem sameWest {v : List Action} {x : Row} {t : Nat} {j : Int} {s : Bool}
    (h : Board (run x t) j (v.map Action.raw) s)
    (f : Pin.Fits (horizon v t) (dest v j)) :
    ∃z : Row,Pin.Port (run z (horizon v t)) (dest v j) ∧
      run z (horizon v t) (dest v j)=(!eval (v.map Action.sent) s) ∧
      ∀u i,i<13 → run z u i=(if u<t then run x u else film v (run x t) j (u-t)) i := by
  induction v generalizing x t j s with
  | nil =>
    refine ⟨x,Bell.full h,?_,?_⟩
    · have g := h.result.2
      rw [←run_add] at g
      exact g
    intro u i _
    rw [film,←run_add]
    split
    · rfl
    rw [Nat.add_sub_of_le (by omega)]
  | cons a v ih =>
    let y := Back.repair x t j (a.issue (run x t) j)
    have r : run y t=a.issue (run x t) j :=
      (Back.restore (x:=x) (t:=t) (r:=j) (a.bounded (run x t) j)).1
    have e : horizon (a::v) t=horizon v (t+81) := by unfold horizon period;simp;omega
    have p : dest (a::v) j=dest v (j-30) := by unfold dest;simp;omega
    have k : Board (run y (t+81)) (j-30) (v.map Action.raw) (a.sent.act s) := by
      rw [run_add,r]
      exact (a.board h).next
    obtain ⟨z,g,b,m⟩ := ih k (by rwa [←e,←p])
    rw [←e,←p] at g b
    refine ⟨z,g,b,?_⟩
    intro u i c
    by_cases l : u<t
    · have lt : u≤horizon (a::v) t := by unfold horizon;omega
      rw [if_pos l,(f.exterior g lt) i c,(f.exterior (Bell.full h) lt) i c]
    rw [if_neg l,m _ _ c,film]
    by_cases d : u<t+81
    · rw [if_pos d,if_pos (by omega),←r,←run_add,Nat.add_sub_of_le (by omega)]
    rw [if_neg d,if_neg (by omega),run_add y t 81,r,show u-t-81=u-(t+81) by omega]

theorem actions (v : List Action) (s : Bool) :
    Verdict (film v (Bell.code (v.map Action.raw) s) (origin v.length))
      (!eval (v.map Action.sent) s) (date v.length) := by
  let x := Bell.code (v.map Action.raw) s
  have h : Board (run x 0) (origin v.length) (v.map Action.raw) s := by
    have q := Bell.loaded (v.map Action.raw) s
    rw [List.length_map] at q
    exact q
  have p : dest v (origin v.length)=Pin.place (period v.length) := by unfold dest origin;omega
  have e : horizon v 0=period v.length := Nat.zero_add _
  have f : Pin.Fits (horizon v 0) (dest v (origin v.length)) := by
    rw [e,p];exact Pin.ready _
  obtain ⟨z,g,b,m⟩ := sameWest h f
  have r := pin f g
  rw [b,e,p] at r
  apply r.transfer
  intro t i l
  simpa only [Nat.not_lt_zero,if_false,Nat.sub_zero] using m t i (by omega)

theorem attempts (w : List Bool) :
    Verdict (run (Bell.code (Bell.tries w) true)) (w.any id) (date w.length) ∧
    Verdict (film (Bell.changes w) (Bell.code (Bell.idle w.length) true) (origin w.length))
      (w.any id) (date w.length) := by
  have a := program (Bell.loaded (Bell.tries w) true)
  have b := actions (Bell.changes w) true
  rw [Bell.sticky,show (Bell.tries w).length=w.length by simp [Bell.tries]] at a
  rw [Bell.untouched,Bell.changed,Bell.sticky,
    show (Bell.changes w).length=w.length by simp [Bell.changes]] at b
  exact ⟨a,b⟩

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho
