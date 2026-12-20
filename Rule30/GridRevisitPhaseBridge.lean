import Rule30.GridRevisitPhaseAlarm
import Rule30.HiddenFollowPhaseBridgeInput
import Rule30.HiddenTileFirCore

/-!
The live OR/AND controller, a fresh input F, and an arbitrary
multiplexer program terminate in one fixed stationary detector.
The western receiver uses only the number of slots.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Sentry
open HiddenTile HiddenFollow.Phase
open Mux (Slot pairs passed)
open Fir (view)
open Ruler (frame)
open Register (detector)

def time (n : Nat) := 4213+8650*n
def phase (n : Nat) := 55+156*n
def edge (n : Nat) : Int := -5442-11472*↑n
def shift (n : Nat) := edge n-Dock.seam (time n)
def date (n : Nat) := Dock.date (time n)
def site (n : Nat) := -shift n
def field (n : Nat) := view (Dock.receiver (phase n) (time n)) (site n)
def board (a b c f : Bool) (ss : List Slot) :=
  Bridge.load (field ss.length) a b c f (pairs ss)
def row (a b c f : Bool) (ss : List Slot) :=
  view (board a b c f ss) (shift ss.length)
def accepts (d c f : Bool) (ss : List Slot) := !(d && c && f) && passed ss
def limit (n : Nat) := Restart.base (Turn.extent (Dock.size (time n)) 78)-4*↑(time n)

variable {x : Row} {j : Int} {p t : Nat}

theorem viewStrip {k q : Nat} (h : Strip (frame x t) j k q) (r : Int) :
    Strip (frame (view x r) t) (j-r) k q := by
  intro i u
  rw [frame,Fir.view_run,view,show r+(j-r+↑i+↑t)=j+↑i+↑t by omega]
  exact h i u

theorem viewBorder (h : Border (frame x t) j p) (r : Int) :
    Border (frame (view x r) t) (j-r) p := by
  obtain ⟨q,u,v⟩ := h
  exact ⟨q,viewStrip u r,v⟩

theorem west (a b c f : Bool) (ss : List Slot) (i : Int) (l : i<Dock.seam (time ss.length)) :
    row a b c f ss i=Dock.receiver (phase ss.length) (time ss.length) i := by
  rw [row,view,board,Bridge.west _ _ _ _ _ _ _ (by
    rw [Mux.length];unfold shift edge;omega),field,view,site,
    show -shift ss.length+(shift ss.length+i)=i by omega]

theorem exterior (a b c f : Bool) (ss : List Slot) :
    Restart.Past (row a b c f ss) (limit ss.length) ∧
    ∀i,site ss.length+44≤i → row a b c f ss i=false := by
  constructor
  · intro i hi
    have q : i<Dock.seam (time ss.length) := by
      unfold limit Restart.base at hi
      unfold Dock.seam Dock.port Turn.origin Turn.port Buffer.center
      omega
    rw [west _ _ _ _ _ _ q]
    exact Dock.finite _ _ i hi
  intro i u
  rw [row,view,board,Bridge.east _ _ _ _ _ _ _ (by unfold site at u;omega)]

theorem reports (a b c f : Bool) (ss : List Slot) :
    let x := row a b c f ss
    let i := site ss.length
    run x 155 i=(a || b) ∧ run x 375 i=(run x 155 i && c) := by
  have v := Bridge.replay (field ss.length) a b c f (pairs ss)
  dsimp only
  rw [row,Fir.view_run,Fir.view_run,view,view,site,show shift ss.length+ -shift ss.length=0 by omega]
  exact ⟨v.1,v.2.1⟩

theorem boundary (a b c f : Bool) (ss : List Slot) :
    let x := row a b c f ss
    let n := ss.length
    ∃t,t+34*dot (pairs ss)=time n+34*n+34*((a || b) && c && f).toNat ∧
      (∀k,k<t → Border (frame x k) (Dock.seam (time n)) (phase n+k)) ∧
      State.low.On (frame x t) (Dock.seam (time n)) := by
  obtain ⟨g,u,t,e,w,_,r⟩ := Bridge.replay (field ss.length) a b c f (pairs ss)
  rw [u,g,Mux.length] at e
  rw [Mux.length,show -5442-5736*↑(2*ss.length:Nat)=edge ss.length by unfold edge;omega,
      show 55+78*(2*ss.length)=phase ss.length by unfold phase;omega] at w
  rw [Mux.length,show -5442-5736*↑(2*ss.length:Nat)=edge ss.length by unfold edge;omega] at r
  have z : edge ss.length-shift ss.length=Dock.seam (time ss.length) := by unfold shift;omega
  refine ⟨t,by unfold time;omega,fun k l => ?_,?_⟩
  · have b := viewBorder (w k l) (shift ss.length)
    rw [z] at b
    exact b
  have y := viewStrip r (shift ss.length)
  rw [z] at y
  exact y

theorem earliest (ss : List Slot) (d c f : Bool) (t : Nat)
    (e : t+34*dot (pairs ss)=time ss.length+34*ss.length+34*(d && c && f).toNat) :
    time ss.length≤t ∧ (t=time ss.length ↔ accepts d c f ss=true) := by
  obtain ⟨l,q⟩ := Mux.total ss
  rw [accepts,←q,Bool.and_eq_true,decide_eq_true_eq]
  generalize (d && c && f)=b at e ⊢
  cases b <;> simp at e ⊢ <;> omega

theorem fires (a b c f : Bool) (ss : List Slot) (s : Nat) :
    detector.fires (run (row a b c f ss) s) ↔
      s=date ss.length ∧ accepts (a || b) c f ss=true := by
  obtain ⟨t,e,g,q⟩ := boundary a b c f ss
  obtain ⟨l,u⟩ := earliest ss (a || b) c f t e
  rw [Dock.detect (west _ _ _ _ _) g q l (by unfold time phase;omega),u]
  rfl

theorem signal (a b c f : Bool) (ss : List Slot) :
    detector.eventually (row a b c f ss) ↔ accepts (a || b) c f ss=true := by
  constructor
  · rintro ⟨t,h⟩;exact ((fires _ _ _ _ _ t).mp h).2
  exact fun h => ⟨_,(fires _ _ _ _ _ _).mpr ⟨rfl,h⟩⟩

end Rule30.Grid.Revisit.PhaseCounter.Sentry
