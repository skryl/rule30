import Rule30.PentaParityAction

namespace Rule30.Penta.Parity
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
set_option Elab.async false
variable {w v u : Word} {t k m n : Nat}

open Watched.Control.Seven.Edge.Sound
open RelayGate
open Rule30.Two.Feedback.Five (packet eval)

def releaseRow (w : Word) := run (board w) (Fold.endAt w.length)

theorem rewire (w : Word) (y : Row)
    (eq : ∀j<Fold.feedback w.length,y j=releaseRow w j) :
    alarmBit.eventually y ↔ y (Fold.feedback w.length)=true := by
  rw [←(Fold.geometry w.length).2.2.1] at eq ⊢
  exact (Shell.control (Shell.same (result w).1 eq)).1

theorem toggled (w : Word) (a : w.length%2=1) :
    alarmBit.eventually (Recurrent.toggle (releaseRow w) (Fold.feedback w.length)) ↔ ¬halts w := by
  have e : ∀j<Fold.feedback w.length,
      Recurrent.toggle (releaseRow w) (Fold.feedback w.length) j=releaseRow w j := by
    intro j h
    rw [Recurrent.toggle,if_neg (by omega)]
  rw [rewire w _ e,Recurrent.toggle,if_pos rfl,releaseRow,emitted,outcome w a]
  simp

theorem date (w : Word) (a : w.length%2=1) :
    (halts w → Break (board w) (Fold.error w.length)) ∧
    (¬halts w → Rings (board w)) := by
  have e := result w
  rw [outcome w a]
  constructor
  · intro h
    rw [h,Bool.not_false] at e
    rw [←(Fold.geometry w.length).2.2.2]
    exact Shell.broken e
  intro h
  rw [show odd w=true by simpa using h,Bool.not_true] at e
  exact Shell.silent e

/-- Pad with one inactive letter exactly when the length is even.
No program state is needed by this wrapper. -/
def pad (w : Word) := if w.length%2=1 then w else w++[false]

theorem padded (w : Word) : (pad w).length%2=1 ∧ odd (pad w)=odd w := by
  rw [pad]
  split
  · exact ⟨by assumption,rfl⟩
  refine ⟨by simp only [List.length_append,List.length_singleton];omega,?_⟩
  rw [←bit,←bit,Fold.join]
  simp [Fold.parity]

def code := Shell.encode (fun w => Fold.mount (pad w) true true)

theorem compiled (w : Word) : code.row w=board (pad w) := by
  rw [code,Shell.encoded,layout]
  simp only [Fold.mount]

theorem fixed (w : Word) :
    (alarmBit.eventually (code.row w) ↔ halts (pad w)) ∧
    (Failed (code.row w) ↔ odd w=false) := by
  rw [compiled,←(padded w).2,outcome (pad w) (padded w).1]
  have g := equilibrium (pad w) (padded w).1
  rwa [outcome (pad w) (padded w).1] at g


theorem later (w : Word) (h : w.length%2=1) (e : k≤w.length) :
    alarmBit.eventually (run (board w) (Fold.letter k)) ↔ halts w := by
  constructor
  · rintro ⟨i,f⟩
    rw [←run_add] at f
    exact (equilibrium w h).1.mp ⟨_,f⟩
  intro z
  have a : Fold.letter k≤Fold.error w.length := by unfold Fold.letter Fold.error;omega
  refine ⟨Fold.error w.length-Fold.letter k,?_⟩
  rw [←run_add,Nat.add_sub_of_le a]
  exact ((date w h).1 z).first.1

theorem switched (u v : Word) (d : Bool) (h : (u++d::v).length%2=1) :
    let w := u++d::v
    let x := run (board w) (Fold.letter u.length)
    alarmBit.eventually (Recurrent.toggle x (Fold.address w.length u.length)) ↔ ¬halts w := by
  dsimp only
  rw [←launch,later _ (by simpa using h) (by simp),act u v d h]


end Rule30.Penta.Parity
