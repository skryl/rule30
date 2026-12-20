import Rule30.LampStopBorrowTripleSupply
import Rule30.LampStopBorrowDockWest

/-!
A stationary detector for every finite mixed program. Its geometry is
independent of the control values. The output is either a single match
at the scheduled date or no match at any time. The left background is
fixed checkerboard, the right background arbitrary. This construction
does not make a looping program stop itself.
-/
namespace Rule30.LampStop.Borrow.Triple.Chain
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)

def date (p : List Job) := ticks p+1
def origin (p : List Job) := Landing.origin (date p)-drift p
def station (x : Row) (c : Bool) (p : List Job) :=
  supply (origin p) x c p (Landing.post (date p))

theorem boundary (x : Row) (c : Bool) (p : List Job) :
    Landing.Boundary (station x c p) (date p) (date p) (eval c p) := by
  obtain ⟨a,b⟩ := delivery (origin p) x c p (Landing.post (date p))
  exact Landing.connect a b (by unfold origin Landing.origin date;omega)

theorem stationary (x : Row) (c : Bool) (p : List Job) (t : Nat) :
    detector.fires (run (station x c p) t) ↔ t=Dock.date (date p) ∧ eval c p=true :=
  (boundary x c p).detect (k:=0) rfl t

theorem fires (x : Row) (c : Bool) (p : List Job) :
    (∃t,detector.fires (run (station x c p) t)) ↔ eval c p=true :=
  ⟨fun ⟨_,e⟩ => ((stationary _ _ _ _).mp e).2,
    fun h => ⟨_,(stationary _ _ _ _).mpr ⟨rfl,h⟩⟩⟩

theorem exteriors (x : Row) (c : Bool) (p : List Job) :
    Past (station x c p) (Landing.limit (date p) (date p)) ∧
      ∀i,origin p+1<i → station x c p i=x i := by
  refine ⟨(boundary x c p).past,?_⟩
  intro i l
  rw [station,supply,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem control (x : Row) (c b : Bool) (p : List Job) :
    put (station x c p) (origin p+1) b=station x b p :=
  toggle _ _ _ _ _ _

theorem raw (x : Row) (c : Bool) (p s : List Job) :
    let y := station x c (p++s)
    let k := seam (origin (p++s)) p
    run y (ticks p) (k+1)=eval c p ∧
      Port (run y (ticks p)) k (eval c p) (code s []) := by
  have e := reach (p:=p) (u:=s) (prepared (origin (p++s)) x c (p++s)
    (Landing.post (date (p++s))) 0)
  exact ⟨e.state,e⟩

theorem test_two (x : Row) (c : Bool) (w : List Bool) (t : Nat) :
    let p := [Job.word .all .third w]
    detector.fires (run (station x c p) t) ↔
      t=Dock.date (date p) ∧ number w=2 := by
  dsimp only
  rw [stationary,eval,eval,Job.value,example_two]

end Rule30.LampStop.Borrow.Triple.Chain
