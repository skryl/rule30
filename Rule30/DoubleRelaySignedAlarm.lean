import Rule30.DoubleRelaySignedSource

/-! The underflow of the chosen Y operation reaches the fixed detector.
The intervention is on the row after X has finished, before Y is told
which operation to perform. -/
namespace Rule30.Two.SignedRelay
open Recurrent Feedback Feedback.Five

def bell := Device.key 4
def rest (l : Nat) := 7+5*l+2
def ticks (k l : Nat) := 5*k+rest l
def offset (k l : Nat) : Int := Receiver.site (ticks k l)+5*k+5+5*l+1
def endTape (k l : Nat) := release.load (Receiver.arm (ticks k l) bell)
def core (r : Branch) (a k b l : Nat) := start r a k b l (endTape k l)
def seed (r : Branch) (a k b l : Nat) : Row := fun i => core r a k b l (i-offset k l)
def board (r : Branch) (a k b l : Nat) := Receiver.board (ticks k l) bell (seed r a k b l)
def date (k l : Nat) := Receiver.date (ticks k l) bell
def size (k l : Nat) := Handoff.span (Receiver.rounds (ticks k l)) bell+
  Handoff.delay (Receiver.rounds (ticks k l)) bell

def site (k l : Nat) : Int := offset k l-5*k+1
def edited (r : Branch) (a k b l : Nat) :=
  toggle (run (seed r a k b l) (5*k)) (site k l)
def revised (r : Branch) (a k b l : Nat) :=
  toggle (run (board r a k b l) (5*k)) (6*↑(size k l)+site k l)

private theorem accept (v : Bool) : bell.action (Receiver.result v)=0 ↔ v=true := by
  cases v <;> decide +kernel

theorem positive (k l : Nat) : 0≤offset k l := by
  have b := Receiver.timing (ticks k l)
  unfold offset Receiver.site
  unfold ticks rest at *
  omega

private def place (z : Row) (k l : Nat) : Row := fun j => z (j-(offset k l-5*k))

private theorem view (r : Branch) (a k b l : Nat) :
    run (seed r a k b l) (5*k)=place (visit (core r a k b l) k) k l := by
  funext i
  unfold seed place visit
  rw [translate]
  congr 1;omega

private theorem alternate (r : Branch) (a k b l : Nat) :
    edited r a k b l=place (change (visit (core r a k b l) k)) k l := by
  funext i
  rw [edited,view]
  unfold place change toggle site
  split <;> split <;> first | rfl | omega

theorem position (r : Branch) (a k b l : Nat) :
    revised r a k b l=Receiver.board (ticks k l) bell (edited r a k b l) := by
  funext i
  unfold revised edited board Receiver.board Handoff.board Wall.place toggle size
  rw [translate]
  split <;> split <;> first | rfl | omega

private theorem align (k l : Nat) (z : Row) :
    Receiver.focus (ticks k l) (run (place z k l) (rest l))=
      report (visit (route z) l) := by
  funext i
  unfold Receiver.focus place report visit route rest
  rw [translate,translate,←run_add,translate,←run_add]
  congr 1 <;> unfold offset <;> omega

variable {a k b l : Nat} {m : Move} {z : Row}

private theorem ready (h : response (route z) l b m (endTape k l)) :
    let x := run (place z k l) (rest l)
    Receiver.Ready x (ticks k l) bell ∧ x (Receiver.site (ticks k l))=m.rejected b := by
  obtain ⟨_,_,r,p,s⟩ := h
  obtain ⟨c,d⟩ := finish p s
  have u := (congrFun (align k l z) 0).trans (d.trans r)
  rw [Receiver.focus,Int.zero_add] at u
  exact ⟨by rw [Receiver.Ready,align];exact c,u⟩

theorem contact (r : Branch) (fa : a<2^k) (fb : b+1<2^l) :
    let x := run (seed r a k b l) (ticks k l)
    let y := run (edited r a k b l) (rest l)
    Receiver.Ready x (ticks k l) bell ∧
    x (Receiver.site (ticks k l))=(r.choose (decide (a=0))).rejected b ∧
    Receiver.Ready y (ticks k l) bell ∧
    y (Receiver.site (ticks k l))=(r.choose (!decide (a=0))).rejected b := by
  obtain ⟨_,_,_,u,v⟩ := both r (endTape k l) fa fb
  dsimp only
  rw [show run (seed r a k b l) (ticks k l)=
    run (run (seed r a k b l) (5*k)) (rest l) from run_add _ _ _,view,alternate]
  exact ⟨(ready u).1,(ready u).2,ready v⟩

theorem pulse (r : Branch) (fa : a<2^k) (fb : b+1<2^l) (t : Nat) :
    detector.fires (run (board r a k b l) t) ↔
      t=date k l ∧ r.choose (decide (a=0))=.down ∧ b=0 := by
  obtain ⟨u,v,_⟩ := contact r fa fb
  rw [board,Receiver.pulse u,v,accept]
  simp [Move.rejected,date]

theorem exterior (r : Branch) (fa : a<2^k) (fb : b+1<2^l) :
    Pad.Fixed (seed r a k b l) (size k l) ∧
    ∀ j≥offset k l+6, seed r a k b l j=false := by
  refine ⟨Handoff.exterior (Receiver.live (contact r fa fb).1),?_⟩
  intro j hi
  rw [seed,core,start,if_neg (by omega),if_neg (by omega)]

theorem editedPulse (r : Branch) (fa : a<2^k) (fb : b+1<2^l) (t : Nat) :
    detector.fires (run (revised r a k b l) t) ↔
      5*k+t=date k l ∧ r.choose (!decide (a=0))=.down ∧ b=0 := by
  obtain ⟨h,_,g,e⟩ := contact r fa fb
  have bnd : ticks k l≤13*Receiver.rounds (ticks k l) := by
    have := (Receiver.timing (ticks k l)).1
    unfold Receiver.rounds;omega
  have p := Receiver.transfer g
  have f : Handoff.arrival (Receiver.rounds (ticks k l)) (ticks k l)
      (run (edited r a k b l) (rest l))=
      Handoff.arrival (Receiver.rounds (ticks k l)) (5*k) (edited r a k b l) := by
    funext j
    rw [Handoff.arrival,Handoff.arrival,←run_add]
    congr 1;unfold ticks at *;omega
  rw [f,e] at p
  have same (j : Int) (hj : j< -(↑(5*k:Nat):Int)) :
      edited r a k b l j=run (seed r a k b l) (5*k) j := by
    have := positive k l
    rw [edited,toggle,if_neg (by unfold site;omega)]
  have u := Handoff.resumed (Handoff.guarded (Receiver.live h))
    (show 5*k≤13*Receiver.rounds (ticks k l) by unfold ticks at *;omega) same p t
  rw [accept] at u
  rw [position]
  simpa [Move.rejected,Receiver.board,date,Receiver.date] using u

end Rule30.Two.SignedRelay
