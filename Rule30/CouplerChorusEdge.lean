import Rule30.CouplerChorusLine

/-! The first high on a second stationary column supplies the
arming event. There is no date input to either sensor. Selecting
the two positions still needs the event's predicted coordinates. -/
namespace Rule30.Coupler.Chorus
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open QueueVeto.FuseLine (relay)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

def Wake (x : Row) (z : Int) (t : Nat) :=
  run x t z=true ∧ ∀v,v<t → run x v z=false

theorem unique {x : Row} {z : Int} {t v : Nat} (l : Wake x z t) (r : Wake x z v) :
    t=v := by
  rcases Nat.lt_trichotomy t v with a|a|a
  · exact False.elim (Bool.false_ne_true ((r.2 t a).symm.trans l.1))
  · exact a
  exact False.elim (Bool.false_ne_true ((l.2 v a).symm.trans r.1))

def Admits (x : Row) (z s : Int) := ∃t,Wake x z t ∧ Hear (run x t) s

variable (P u : Word) (j n : Nat)
def east : Int := ↑(Queue.Fast.raw (prog P)).length+1
def wakeSite := east P+Current.offset P u+↑(time P u j n)

theorem led : Current.yard P (east P)=true := by
  rw [Current.header _ _ (by unfold east;omega)]
  let w := Queue.Fast.raw (prog P)
  let q := Queue.Flare.Focus.train w
  have h : ∀i>east P,q.seed i=false := HeadSplit.above _ _
  have e := (Pulse.dark h 1).1
  apply Eq.trans e
  change HeadSplit.header w.length (Watched.pack w) (↑w.length+1)=true
  simp [HeadSplit.header]

theorem raisedAt :
    Wake ((Current.encode P).row u) (wakeSite P u j n) (time P u j n) := by
  rw [Current.installed]
  constructor
  · rw [wakeSite,time,Current.place,Clock.fixed _ _ _
      (by rw [show (clock P).d=0 by rfl];unfold east;omega)]
    exact led P
  intro v l
  have h : ∀i>east P+Current.offset P u,Current.setup P u i=false := by
    intro i r
    apply Current.east
    unfold Current.endAt
    unfold east at r
    omega
  have z := (Pulse.dark h v).2 (wakeSite P u j n-↑v) (by unfold wakeSite;omega)
  rw [Ruler.frame,Int.sub_add_cancel] at z
  exact z

theorem receives :
    Admits ((Current.encode P).row u) (wakeSite P u j n) (station P u j n) ↔
      Current.Heard P u j n 0 := by
  have y := raisedAt P u j n
  rw [Current.Heard,run,line]
  constructor
  · rintro ⟨t,h,k⟩
    rw [unique h y,Current.installed] at k
    exact k
  intro h
  refine ⟨_,y,?_⟩
  rw [Current.installed]
  exact h

end Rule30.Coupler.Chorus
