import Rule30.DoubleRelayRestoreSource

/-!
An alarm at one fixed detector for every tick. Ordinary use needs no
intervention. Reversing one stored intermediate bit, at either of two
dates per live digit, changes the effective X value on the same board.
-/
namespace Rule30.Two.SignedRelay.Restore
open Recurrent Feedback Feedback.Five

def rest (l : Nat) := 5+7+5*l+2
def ticks (k l : Nat) := 11*k+rest l
def offset (k l : Nat) : Int := Receiver.site (ticks k l)+7*k+3+5+5*l+1
def endTape (k l : Nat) := release.load (Receiver.arm (ticks k l) bell)
def core (r : Branch) (a k b l : Nat) := start r a k b l (endTape k l)
def seed (r : Branch) (a k b l : Nat) : Row := fun j => core r a k b l (j-offset k l)
def board (r : Branch) (a k b l : Nat) := Receiver.board (ticks k l) bell (seed r a k b l)
def date (k l : Nat) := Receiver.date (ticks k l) bell
def size (k l : Nat) := Handoff.span (Receiver.rounds (ticks k l)) bell+
  Handoff.delay (Receiver.rounds (ticks k l)) bell

def switched (r : Branch) (a k b l i : Nat) (e : Cut) :=
  toggle (run (seed r a k b l) (tick i e)) (offset k l+site i e)
def revised (r : Branch) (a k b l i : Nat) (e : Cut) :=
  toggle (run (board r a k b l) (tick i e)) (6*↑(size k l)+(offset k l+site i e))

private theorem accept (v : Bool) : bell.action (Receiver.result v)=0 ↔ v=true := by
  cases v <;> decide +kernel

theorem positive (k l : Nat) : 0≤offset k l := by
  have b := Receiver.timing (ticks k l)
  unfold offset Receiver.site
  unfold ticks rest at *
  omega

private def place (z : Row) (k l : Nat) : Row := fun j => z (j-(offset k l-7*k))

private theorem viewAt (r : Branch) (a k b l : Nat) :
    run (seed r a k b l) (11*k)=place (terminal (run (core r a k b l)) k) k l := by
  funext j
  unfold seed place terminal
  rw [translate]
  congr 1;omega

variable {a k b l i : Nat} {e : Cut} {m : Move} {z : Row}

theorem early (j : i<k) (e : Cut) : tick i e≤11*k := by
  have := e.bounds
  unfold tick;omega

private theorem alternate (r : Branch) (a b l : Nat) (j : i<k) (e : Cut) :
    run (switched r a k b l i e) (11*k-tick i e)=
      place (terminal (edited (core r a k b l) i e) k) k l := by
  have v : switched r a k b l i e=fun s => changed (core r a k b l) i e (s-offset k l) := by
    funext s
    unfold switched seed changed toggle
    rw [translate]
    split <;> split <;> first | rfl | omega
  funext s
  rw [v,translate,place,terminal,edited,if_neg (by have := early j e;omega)]
  congr 1;omega

theorem position (r : Branch) (a k b l i : Nat) (e : Cut) :
    revised r a k b l i e=Receiver.board (ticks k l) bell (switched r a k b l i e) := by
  funext j
  unfold revised switched board Receiver.board Handoff.board Wall.place toggle size
  rw [translate]
  split <;> split <;> first | rfl | omega

private theorem align (k l : Nat) (z : Row) :
    Receiver.focus (ticks k l) (run (place z k l) (rest l))=
      report (visit (turn z) l) := by
  funext j
  unfold Receiver.focus place report visit turn route cross rest
  rw [translate,translate,←run_add,translate,←run_add,translate,←run_add]
  unfold offset
  congr 1 <;> omega

private theorem ready (h : response (turn z) l b m (endTape k l)) :
    let x := run (place z k l) (rest l)
    Receiver.Ready x (ticks k l) bell ∧ x (Receiver.site (ticks k l))=m.rejected b := by
  obtain ⟨_,_,r,p,s⟩ := h
  obtain ⟨c,d⟩ := finish p s
  have u := (congrFun (align k l z) 0).trans (d.trans r)
  rw [Receiver.focus,Int.zero_add] at u
  exact ⟨by rw [Receiver.Ready,align];exact c,u⟩

theorem contact (r : Branch) (fa : a<2^k) (fb : b+1<2^l) :
    let x := run (seed r a k b l) (ticks k l)
    Receiver.Ready x (ticks k l) bell ∧
    x (Receiver.site (ticks k l))=(r.choose (decide (a=0))).rejected b := by
  have t := (machine r (endTape k l) fa fb).2.2.2
  dsimp only
  rw [ticks,run_add,viewAt]
  exact ready t.yBank

theorem editedContact (r : Branch) (fa : a<2^k) (fb : b+1<2^l)
    (j : i<k) (move : e.change=true) (ok : e=.restored → 2^i ∣ a) :
    let x := run (switched r a k b l i e) (ticks k l-tick i e)
    Receiver.Ready x (ticks k l) bell ∧
    x (Receiver.site (ticks k l))=(r.choose (decide ((a ^^^ 2^i)=0))).rejected b := by
  have t := modified r (endTape k l) fa fb j move ok
  dsimp only
  rw [show ticks k l-tick i e=11*k-tick i e+rest l by have := early j e;unfold ticks;omega,
    run_add,alternate _ _ _ _ j]
  exact ready t.yBank

theorem pulse (r : Branch) (fa : a<2^k) (fb : b+1<2^l) (t : Nat) :
    detector.fires (run (board r a k b l) t) ↔
      t=date k l ∧ r.choose (decide (a=0))=.down ∧ b=0 := by
  obtain ⟨u,v⟩ := contact r fa fb
  rw [board,Receiver.pulse u,v,accept]
  simp [Move.rejected,date]

theorem exterior (r : Branch) (fa : a<2^k) (fb : b+1<2^l) :
    Pad.Fixed (seed r a k b l) (size k l) ∧
    ∀ j≥offset k l+10, seed r a k b l j=false := by
  refine ⟨Handoff.exterior (Receiver.live (contact r fa fb).1),?_⟩
  intro j hi
  rw [seed,core,start,if_neg (by omega),if_neg (by omega)]

theorem editedPulse (r : Branch) (fa : a<2^k) (fb : b+1<2^l)
    (j : i<k) (move : e.change=true) (ok : e=.restored → 2^i ∣ a) (t : Nat) :
    detector.fires (run (revised r a k b l i e) t) ↔
      tick i e+t=date k l ∧ r.choose (decide ((a ^^^ 2^i)=0))=.down ∧ b=0 := by
  have h := (contact r fa fb).1
  obtain ⟨g,v⟩ := editedContact r fa fb j move ok
  have bnd : ticks k l≤13*Receiver.rounds (ticks k l) := by
    have := (Receiver.timing (ticks k l)).1
    unfold Receiver.rounds;omega
  have a0 : tick i e≤ticks k l := by have := early j e;unfold ticks;omega
  have p := Receiver.transfer g
  have f : Handoff.arrival (Receiver.rounds (ticks k l)) (ticks k l)
      (run (switched r a k b l i e) (ticks k l-tick i e))=
      Handoff.arrival (Receiver.rounds (ticks k l)) (tick i e) (switched r a k b l i e) := by
    funext s
    rw [Handoff.arrival,Handoff.arrival,←run_add]
    congr 1;omega
  rw [f,v] at p
  have same (s : Int) (hs : s< -(tick i e:Int)) :
      switched r a k b l i e s=run (seed r a k b l) (tick i e) s := by
    have := positive k l
    have := siteBound i e
    rw [switched,toggle,if_neg (by omega)]
  have u := Handoff.resumed (Handoff.guarded (Receiver.live h))
    (show tick i e≤13*Receiver.rounds (ticks k l) by omega) same p t
  rw [accept] at u
  rw [position]
  simpa [Move.rejected,Receiver.board,date,Receiver.date] using u

end Rule30.Two.SignedRelay.Restore
