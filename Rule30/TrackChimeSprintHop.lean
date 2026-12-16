import Rule30.TrackChimeCourierLine

namespace Rule30.TrackChime.Sprint
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

/-! A family of long westbound hops. The skew uses a single eastward
lane followed by arbitrarily many westward Holly spins. A short ordinary
sequence restores the same five-cell interface. -/

structure Hop where
  lane : Nat
  spins : Nat
  turns : List Nat
  room : 148≤lane
  left : lane≤1451+7*spins
  reset : ∀b,action turns (turn spins (Gate.branch b))=Courier.label b

def ticks (h : Hop) := 4264+10*h.lane+16*h.spins+duration h.turns
def width (h : Hop) := 1451+7*h.spins-h.lane
def aim (h : Hop) (y : Row) := route reader h.lane (supply (carry h.spins y))
def load (h : Hop) (y : Row) := Gate.target (aim h (Sequence.lay (h.turns.map command) y))
def move (h : Hop) (x : Row) := view (run x (ticks h)) (-↑(width h))

variable {x y : Row} {b : Bool} {i : Nibble}

theorem skew (h : Hop) (g : Ready x (aim h y) i) :
    Ready (view (run x (3782+10*h.lane+16*h.spins))
      (↑h.lane-1291-7*↑h.spins)) y (turn h.spins i) := by
  have v := home.arrived (n:=h.lane) (y:=carry h.spins y) g h.room
  have u := Holly.Home.Sixteen.Ready.after (k:=h.spins) (y:=y) v
  have e : Holly.Home.Sixteen.orbit
      (view (run x (3782+10*h.lane)) (↑h.lane-1291)) h.spins=
      view (run x (3782+10*h.lane+16*h.spins)) (↑h.lane-1291-7*↑h.spins) := by
    funext j
    rw [Holly.Home.Sixteen.orbit,Fir.view_run,←run_add,view,view,view]
    congr 1;omega
  rw [turn_phase]
  rwa [e] at u

theorem returnLabel (h : Hop) (g : Courier.Port x (load h y) b) :
    Ready (move h x) y (Courier.label b) := by
  have a := Courier.approach (y:=aim h (Sequence.lay (h.turns.map command) y)) g
  have v := Sequence.perform (ks:=h.turns) (y:=y) (skew h a)
  have e : run (view (run (view (run x 482) (-160)) (3782+10*h.lane+16*h.spins))
      (↑h.lane-1291-7*↑h.spins)) (duration h.turns)=move h x := by
    funext j
    rw [Fir.view_run,Fir.view_run,Fir.view_run,←run_add,←run_add,
      view,view,move,ticks,width,view]
    have := h.left
    congr 1 <;> omega
  rwa [e,h.reset] at v

theorem send (h : Hop) (g : Courier.Port x (load h y) b) :
    Courier.Port (move h x) y b := Courier.collect (returnLabel h g)

theorem same (h : Hop) {j : Int} (l : j<0)
    (g : ∀k : Int,j+↑(ticks h+width h:Nat)≤k → k<0 → x k=y k) :
    load h x j=load h y j := by
  apply Direct.agrees (n:=(-j-642).toNat) _ 482 642 Gate.patch Gate.edges _ (by omega) l
  intro u a z
  apply route_same reader h.lane z
  intro v c d
  apply home.cut d
  intro w f p
  apply carry_same h.spins p
  intro r s e
  apply Sequence.same _ e
  intro k m b
  have := h.left
  have q : reader.width=1661 := rfl
  rw [Sequence.size_map] at m
  exact g _ (by unfold ticks width;omega) b

end Rule30.TrackChime.Sprint
