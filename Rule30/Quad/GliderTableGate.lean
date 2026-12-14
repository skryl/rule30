import Rule30.Quad.GliderTableFinish
import Rule30.Quad.GliderRewind
import Rule30.Quad.GliderTableRoutes
import Rule30.Quad.GliderTableCarry
import Rule30.Quad.GliderTableLow
import Rule30.Quad.GliderTableHigh

/-!
A selector takes one of two literal cells and writes its value
onto a standard marker. A transmission stage accepts the marker
even when its selector bit alone is replaced.
-/
namespace Rule30.Quad.Glider.Table
open Packet Ruler

def pick (a b q : Bool) := if q then b else a

theorem selectPath (a b q : Bool) : Reach (begin a b q) (goal (pick a b q)) := by
  have z : Reach lookupZero (goal false) := fun {_} {_} => lookupZeroPass.seq endZeroPass (by decide) (by decide)
  have u : Reach lookupOne (goal true) := fun {_} {_} => lookupOnePass.seq endOnePass (by decide) (by decide)
  cases a <;> cases b <;> cases q
  · exact fun {_} {_} => pick0Pass.seq z (by decide) (by decide)
  · exact fun {_} {_} => pick1Pass.seq z (by decide) (by decide)
  · exact fun {_} {_} => pick2Pass.seq z (by decide) (by decide)
  · exact fun {_} {_} => pick3Pass.seq u (by decide) (by decide)
  · exact fun {_} {_} => pick4Pass.seq u (by decide) (by decide)
  · exact fun {_} {_} => pick5Pass.seq z (by decide) (by decide)
  · exact fun {_} {_} => pick6Pass.seq u (by decide) (by decide)
  · exact fun {_} {_} => pick7Pass.seq u (by decide) (by decide)

theorem transferPath (q v : Bool) : Reach (carry q v) (goal v) := by
  have z : Reach joinZero (goal false) := fun {_} {_} => joinZeroPass.seq endZeroPass (by decide) (by decide)
  have u : Reach joinOne (goal true) := fun {_} {_} => joinOnePass.seq endOnePass (by decide) (by decide)
  cases q <;> cases v
  · exact fun {_} {_} => carry0Pass.seq z (by decide) (by decide)
  · exact fun {_} {_} => carry1Pass.seq u (by decide) (by decide)
  · exact fun {_} {_} => carry2Pass.seq z (by decide) (by decide)
  · exact fun {_} {_} => carry3Pass.seq u (by decide) (by decide)

def Port (x : Row) (j : Int) (q : Bool) := Has x j (span q) (mark q)
def Signal (x : Row) (j : Int) (q v : Bool) := Has x j (span q) (redirect q v)
def Stored (x : Row) (j : Int) (a b : Bool) := Has x j 2753 (table a b)

variable {x : Row} {j : Int} {a b q v : Bool}

theorem Port.bit (h : Port x j q) : x (j+5)=q :=
  (h 5 (by cases q <;> decide)).symm.trans (by cases q <;> decide)

theorem Signal.bit (h : Signal x j q v) : x (j+5)=v :=
  (h 5 (by cases q <;> decide)).symm.trans (by cases q <;> cases v <;> decide)

theorem Port.signal (h : Port x j q) : Signal x j q q := by
  unfold Signal redirect
  simp only [Bool.xor_self,Bool.toNat_false,Nat.zero_shiftLeft,Nat.xor_zero]
  exact h

theorem Port.replace (h : Port x j q) (v : Bool) : Signal (Courier.set x (j+5) v) j q v := by
  intro i hi
  by_cases e : i=5
  · rw [e,Courier.set,if_pos (by omega)]
    cases q <;> cases v <;> decide
  rw [Courier.set,if_neg (by omega),redirect,Nat.testBit_xor,h i hi]
  have t : (32:Nat).testBit i=false := by
    rw [show (32:Nat)=2^5 by decide,Nat.testBit_two_pow]
    simp [e,Ne.symm e]
  cases q <;> cases v <;> simp [t]

theorem Stored.bits (h : Stored x j a b) :
    x (j+2688)=a ∧ x (j+2735)=b ∧ x (j+5)=true := by
  exact ⟨(h 2688 (by decide)).symm.trans (by cases a <;> cases b <;> decide +kernel),
    (h 2735 (by decide)).symm.trans (by cases a <;> cases b <;> decide +kernel),
    (h 5 (by decide)).symm.trans (by cases a <;> cases b <;> decide +kernel)⟩

theorem cross (h : Stored x j a b) (p : Port x (j+2753) q) :
    Stable x j 0 2114 ∧ Port (frame x 2114) j (pick a b q) :=
  selectPath a b q (Has.append h p)

theorem carryOn (h : Has x j 2753 track) (p : Signal x (j+2753) q v) :
    Stable x j 0 2114 ∧ Port (frame x 2114) j v :=
  transferPath q v (Has.append h p)

end Rule30.Quad.Glider.Table
