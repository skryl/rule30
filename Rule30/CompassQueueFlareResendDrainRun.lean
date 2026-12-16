import Rule30.CompassQueueFlareResendDrainBoard

/-! The moving reader witnesses every live transition. Its first
empty launch is terminal. The other input keeps writing. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

open Pulse (Word)
open Focus.Path (state)
open CTS (halted)
open Binary (age parse Move)

def active (b : Bool) (k : Nat) := b=true ∨ k<4

theorem running {b : Bool} (l : active b k) : Focus.Path.live program (input b) (k+1) := by
  intro i hi
  cases b with
  | true => exact ongoing i
  | false =>
    have r : k<4 := l.resolve_left (by decide)
    exact fun e => absurd ((empty i).mp e) (by omega)

variable (n : Nat)

theorem moves (b : Bool) (k : Nat) (l : active b k) :
    let q := clock n b
    let s := source b k
    Binary.State q s (time b k) ∧
    parse q 3 (q.row (time b k)) k s.tape=true ∧
    ∃ t,0<t ∧ (∀ d,Move q [2,1] (q.row (time b k)) d ↔ d=t) ∧
      time b k+t=time b (k+1) ∧ Binary.State q (CTS.next s) (time b (k+1)) := by
  obtain ⟨v,r,t,u,d,e,g⟩ := Binary.move (loaded n b) rfl (running l)
  rw [e] at g
  exact ⟨v,r,t,u,d,e,g⟩

theorem disabled :
    let q := clock n false
    Binary.State q (source false 4) 57 ∧
    (∀ k v, parse q 3 (q.row 57) k v=true ↔ k=4 ∧ v=[]) ∧
    (∀ t,¬Move q [2,1] (q.row 57) t) := by
  let q := clock n false
  have s : Binary.State q (source false 4) 57 := by
    obtain ⟨_,_,_,_,_,_,g⟩ := moves n false 3 (.inr (by decide))
    exact g
  refine ⟨s,?_,?_⟩
  · intro k v
    exact (Binary.parsed q (n:=57) (j:=4) (u:=[]) (m:=3) rfl (Nat.zero_le _) k v).trans
      (by rw [eq_comm (a:=4)])
  intro t u
  exact ((Binary.transition q (loaded n false) s).1.mp ⟨t,u⟩) rfl

theorem continues (k : Nat) :
    let q := clock n true
    (∃ t,Move q [2,1] (q.row (time true k)) t) ∧
    ∀ j,¬parse q 3 (q.row (time true k)) j []=true := by
  obtain ⟨v,_,t,_,d,_,_⟩ := moves n true k (.inl rfl)
  obtain ⟨j,_,e,l⟩ := v
  refine ⟨⟨t,(d _).mpr rfl⟩,?_⟩
  intro i m
  exact ongoing k ((Binary.parsed _ e (m:=3) l i []).mp m).2.symm

theorem generated :
    let q := clock n false
    parse q 3 (q.row 21) 2 [false,false]=true ∧
    parse q 3 (q.row 33) 3 [false]=true ∧
    q.row 21 (q.tap 4)=false ∧ q.row 33 (q.tap 4)=false ∧
    q.row 57 (q.tap 5)=false := by
  refine ⟨(moves n false 2 (.inr (by decide))).2.1,
    (moves n false 3 (.inr (by decide))).2.1,?_⟩
  dsimp only
  rw [tap4,tap5,physical,physical,physical,
    show site n+19+↑(21:Nat)=site n+40 by omega,
    show site n+19+↑(33:Nat)=site n+52 by omega,
    show site n+17+↑(57:Nat)=site n+74 by omega]
  exact (slots n false).2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain
