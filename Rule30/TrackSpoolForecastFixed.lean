import Rule30.TrackSpoolForecastPin

/-!
On the actual fixed eight-rule compiler, strip position 162321
is high once exactly when the encoded program halts. Indexing is
zero based. These are the original inputs with no extra prefix.
-/
namespace Rule30.TrackSpool.Forecast
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Herald (strip)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

theorem exitPC : (finish 0).pc.val=173 := by decide +kernel

theorem position : pinIndex=162321 := by
  change 3+3*(312*(finish 0).pc.val+104*1+52*0+26*1+0)=_
  rw [exitPC]

def word (x : Nat) := Switch.Universal.word x
def traceAt (x n : Nat) := strip (times Track.Fixed.P (word x) n)
def high (x n : Nat) := (traceAt x n)[162321]?=some true

theorem identity (x n : Nat) : high x n ↔
    (iterateSource (Track.step control) (initial x) (n+1))[0]?=some finalLetter := by
  have f := load alphabet control (Weave.Counter.Small.present (Track.Fixed.start x))
  have g := (Weave.Counter.Small.correct Universal.program (Track.Fixed.start x)).1
  rw [high,←position]
  exact every alphabet control (Weave.Counter.Small.nonempty _) g f finalLetter n

theorem ends {x n : Nat} (h : high x n) :
    iterateSource (Track.step control) (initial x) (n+2)=[] := by
  have a := (identity x n).mp h
  rw [show n+2=n+1+1 by omega,Two.Quotient.compose,iterateSource,iterateSource]
  obtain ⟨u,e⟩ := List.head?_eq_some_iff.mp (List.head?_eq_getElem?.trans a)
  rw [e,Track.step,show kind control (finalLetter::u)=.halt from lastKind]

theorem later {x i j : Nat} (h : high x i) (l : i<j) : ¬high x j := by
  intro p
  have q := (identity x j).mp p
  rw [show j+1=i+2+(j+1-(i+2)) by omega,Two.Quotient.compose,ends h,Herald.blank] at q
  contradiction

theorem once {x i j : Nat} (h : high x i) (k : high x j) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (later h l k)
  · exact l
  exact False.elim (later k l h)

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem universal :
    (∃n,high (Universal.number p s) n) ↔ Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨n,h⟩
    have e := (Weave.Counter.Small.correct Universal.program
      (Track.Fixed.start (Universal.number p s))).2
    exact (e.trans (Universal.fixed p s)).mp ⟨n+2,ends h⟩
  intro h
  obtain ⟨n,z⟩ := leading p s h
  exact ⟨n,(identity _ _).mpr z⟩

theorem exhaustion :
    (∃n,high (Universal.number p s) n) ↔
      Halts CTS.next CTS.halted (CTS.initial Track.Fixed.source (Track.Fixed.input p s)) :=
  (universal p s).trans (Track.Fixed.correct p s).symm

end Rule30.TrackSpool.Forecast
