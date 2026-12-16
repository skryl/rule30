import Rule30.WatchHeadCanalHarborDetector

import Rule30.WatchHeadCanalHarborCheck

/-! Across three initial payloads and all four settings of
the two diagnostic switches, the stationary answer is the
NOR of the two actual moving rail values. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
open Fast (Top)

theorem atCell (x : Row) (j : Nat) (p : Bool) :
    changeCell x j p ↑j=(x ↑j ^^ p) := by
  cases p <;> simp [changeCell,Flare.Copy.flip]

def test (key : Option Bool) : Trial := ⟨key,false,false⟩

theorem sample (key : Option Bool) (j t : Nat) :
    run (board key) t (42+↑j+↑t)=
      (Watched.Control.Motion.Vault.Ray.walk (fuel key) t).testBit j :=
  ((test key).upper).run t j

set_option maxRecDepth 6000

theorem values (key : Option Bool) :
    run (board key) 768 812=(key==some false) ∧
    run (board key) 768 810=key.isSome := by
  rw [show (812:Int)=42+↑(2:Nat)+↑(768:Nat) by decide,
    show (810:Int)=42+↑(0:Nat)+↑(768:Nat) by decide,sample,sample]
  rcases key with (_|(_|_)) <;> decide +kernel

namespace Trial
variable (c : Trial)

theorem initial (t : Nat) (l : t<768) : c.history t=run (board c.key) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [history,c.idle (by omega),ih (by omega),run]

theorem overwrite :
    c.history 768=changeCell (changeCell (run (board c.key) 768) 812 c.v) 810 c.w := by
  rw [show 768=767+1 by decide,history,revise,if_pos (by decide),c.initial _ (by decide)]
  rfl

theorem contacts :
    c.history 768 812=c.A ∧ c.history 768 810=c.B := by
  obtain ⟨a,b⟩ := values c.key
  rw [c.overwrite,untouched _ _ _ 812 (by decide)]
  change changeCell _ _ _ ↑(812:Nat)=_ ∧ changeCell _ _ _ ↑(810:Nat)=_
  rw [atCell,atCell,untouched _ _ _ ↑(810:Nat) (by decide)]
  exact ⟨congrArg (· ^^ c.v) a,congrArg (· ^^ c.w) b⟩

end Trial

theorem joint (c : Trial) (r : Bool) (t : Nat) :
    let x := c.history 768
    (reply r).fires (c.history t) ↔
      t=3380 ∧ r=(!(x 812 || x 810)) := by
  dsimp only
  rw [c.contacts.1,c.contacts.2]
  exact c.reports (verified c) r t

theorem west (c : Trial) :
    let x := c.history 768
    c.history 3380 340=(!(x 812 || x 810)) ∧
    c.history 3381 339=(x 812 || x 810) := by
  dsimp only
  rw [c.contacts.1,c.contacts.2]
  simpa only [Trial.answer,Bool.not_not] using c.westbound (verified c)

theorem plain (key : Option Bool) (t : Nat) :
    (reply true).fires (run (board key) t) ↔ t=3380 ∧ key=none := by
  rw [←ordinary]
  apply Iff.trans ((test key).reports (verified _) _ _)
  rcases key with (_|(_|_)) <;> simp [test,Trial.answer,Trial.A,Trial.B]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
