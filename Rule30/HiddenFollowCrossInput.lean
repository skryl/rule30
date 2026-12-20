import Rule30.HiddenFollowCross
import Rule30.GridRevisitPhaseWheelRoute

/-!
Two input bits for the wheel. The high bit comes from the earlier
AND-after-OR result E. The low bit is the complement of the result
of a freshly loaded unary program started on E. Its first command
can be a reset, making the two bits independent.

The installer is given the physical wheel position j and *any*
desired continuation w to its west at the common handoff time.
Rewinding w uses only j and the program length.
-/
namespace Rule30.HiddenFollow.Phase.Cross
open HiddenTile
open HiddenTile.Fir (view view_run)
open Grid.Revisit.PhaseCounter
open Tally
open Unary (Op)
open Bridge (Arrival)
open Ruler (frame)

def time (n : Nat) := 3163+3742*n
def phase (n : Nat) := 29+32*n
def anchor (j : Int) (n : Nat) := j+962+1241*↑n
def index (e d : Bool) : Fin 4 := if e then if d then 2 else 3 else if d then 0 else 1

def wire (x : Row) (a b c : Bool) (u : List Op) :=
  patch (Bridge.source x a b c) (-1737) 3 (.sample :: sections u)

def prepare (j : Int) (n : Nat) (w : Row) :=
  Restart.under (Dock.tone (phase n)) j (time n) w
def install (j : Int) (w : Row) (a b c : Bool) (u : List Op) :=
  let k := anchor j u.length
  view (wire (view (prepare j u.length w) k) a b c u) (-k)

theorem bits (e d : Bool) :
    Wheel.Lane.a.state (index e d)=Tap.out d ∧
    Wheel.Lane.a.offset (index e d)=delta e d ∧
    (index e d).val=2*e.toNat+(!d).toNat := by
  cases e <;> cases d <;> decide +kernel

variable {x : Row} {j : Int} {a b c : Bool} {u : List Op} {s : State} {p t : Nat}

theorem loaded (x : Row) (a b c : Bool) (u : List Op) :
    Loop.Refire.East (wire x a b c u) (-1737) (Bridge.word a b c) ∧
    Placed (wire x a b c u) (-1737) 3 (.sample :: sections u) := by
  refine ⟨fun i => ?_,installed _ _ _ _⟩
  rw [wire,Tally.untouched _ _ _ _ _ (.inr (by omega)),Bridge.source,if_pos (by omega),
    show (-1737+↑i+1737:Int).toNat=i by omega]

theorem west (j : Int) (w : Row) (a b c : Bool) (u : List Op) (i : Int)
    (l : i<j-↑(time u.length)) :
    install j w a b c u i=prepare j u.length w i := by
  have f : width (.sample::sections u)=2388+4983*u.length := by
    rw [width,size];change 1194+_= _;omega
  have e : -anchor j u.length+i< -1737-↑(width (.sample::sections u)) := by
    unfold anchor
    unfold time at l
    omega
  rw [install,view,wire,Tally.untouched _ _ _ _ _ (.inl e),Bridge.source,if_neg (by omega),
    view,show anchor j u.length+(-anchor j u.length+i)=i by omega]

theorem rebase (h : Arrival (view x j) (-4125-4983*↑u.length) p s t) :
    Arrival x (j-4125-4983*↑u.length) p s t := by
  have e (n i : Nat) : frame (view x j) n (-4125-4983*↑u.length+↑i)=
      frame x n (j-4125-4983*↑u.length+↑i) := by
    rw [frame,view_run,view,frame]
    congr 1
    omega
  refine ⟨?_,fun i l => by rw [←e];exact h.2.1 i l,h.2.2⟩
  intro n l
  obtain ⟨q,g,k⟩ := h.1 n l
  exact ⟨q,fun i l => by rw [←e];exact g i l,k⟩

theorem view_install (j : Int) (w : Row) (a b c : Bool) (u : List Op) :
    view (install j w a b c u) (anchor j u.length)=
      wire (view (prepare j u.length w) (anchor j u.length)) a b c u := by
  funext i
  rw [view,install,view,show -anchor j u.length+(anchor j u.length+i)=i by omega]

theorem launch (j : Int) (w : Row) (a b c : Bool) (u : List Op) :
    let e := (a || b) && c
    let d := eval e u
    let z := install j w a b c u
    Arrival z (j-↑(time u.length)) (phase u.length) (Tap.out d) (time u.length+delta e d) := by
  obtain ⟨h,r⟩ := loaded (view (prepare j u.length w) (anchor j u.length)) a b c u
  have z := (second r (Bridge.launch h)).2
  have v : ∀ e, (!Tap.value (Bridge.enter e))=e ∧
      1409+12*e.toNat+mark (Bridge.enter e)=1909 := by decide
  rw [(v _).1,(v _).2,←view_install] at z
  have m := rebase (u:=u) z
  rw [show anchor j u.length-4125-4983*↑u.length=j-↑(time u.length) by
    unfold anchor time;omega] at m
  dsimp only
  rw [show time u.length+delta ((a || b) && c) (eval ((a || b) && c) u)=
       1909+871+3742*u.length+383+delta ((a || b) && c) (eval ((a || b) && c) u) by
       unfold time;omega]
  exact m

theorem deliver (j : Int) (w : Row) (a b c : Bool) (u : List Op) :
    let e := (a || b) && c
    let d := eval e u
    let z := run (install j w a b c u) (time u.length)
    Wheel.Edge z j .a (index e d) ∧ ∀i,i<j → z i=w i := by
  have q := launch j w a b c u
  have e : (phase u.length+time u.length)%34=Wheel.Lane.a.phase%34 := by
    change _=30%34
    unfold phase time
    omega
  have h := Wheel.move q e
  rw [Int.sub_add_cancel] at h
  refine ⟨?_,Dock.restore (west j w a b c u) (fun k l => q.1 k (by omega))⟩
  rw [Wheel.Edge,(bits _ _).1,(bits _ _).2.1]
  exact h

end Rule30.HiddenFollow.Phase.Cross
