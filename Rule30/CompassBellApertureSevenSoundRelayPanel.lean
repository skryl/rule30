import Rule30.CompassBellApertureSevenSoundRelayFold

/-! One finite code for the short generated head followed by a
stream of literal commands. The source and the readout use the
same physical orbit. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
open SparseTag (Bits)
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry

def contactAt (n : Nat) : Int := 13462+8085*↑n
def window (n : Nat) := 13281+8085*n
def endAt (n : Nat) := 319+195*n
def feedback (n : Nat) : Int := 13399+7995*↑n
def error (n : Nat) := 42431+25350*n
def letter (j : Nat) := 274+195*j
def address (n j : Nat) : Int := 13418+8085*↑n-90*↑j

def cells (v : Bits) (b c : Bool) := Mark.physical (script v c) b
def clock (v : Bits) (b c : Bool) := Mark.clock (script v c) b

theorem geometry (n : Nat) :
    pin 196 (total n)=contactAt n ∧ stage 196 (total n)=endAt n ∧
      Shell.base (endAt n) 0+33=feedback n ∧ Shell.date (endAt n) 0=error n := by
  unfold pin zero port stage shift ticks total depth Shell.base Shell.distance Canal.site
    contactAt endAt feedback error Shell.date
  omega

theorem terminal (v : Bits) (c : Bool) :
    Mark.ray (script v c).length+15=↑(window v.length) := by
  rw [Mark.ray,size,(geometry _).1]
  unfold contactAt window;omega

def mount (v : Bits) (b c : Bool) : Shell.Strip where
  x := cells v b c
  width := window v.length
  left := Shell.start (deliver (Mark.waiting _ _))
  right := by
    intro i l
    let a := Mark.ray (script v c).length
    rw [←terminal v c] at l
    change a+15<i at l
    have h := Mark.above (script v c) b (i-a).toNat
    rw [show Mark.ray (script v c).length+↑(i-a).toNat=i by change a+_=i;omega] at h
    refine h.trans (Nat.testBit_lt_two_pow ?_)
    exact Nat.lt_of_lt_of_le (show Mark.roof b<2^16 by cases b <;> decide)
      (Nat.pow_le_pow_right (by decide) (by omega))

def strip (w : Bits) := mount w.tail.dropLast (w.headD false) (w.tail.getLastD false)
def code := Shell.encode strip
def data (v : Bits) (b c : Bool) := b::(v++[c])

variable (v : Bits) (b c : Bool)

theorem layout : code.row (data v b c)=cells v b c := by
  rw [code,Shell.encoded]
  change (mount (v++[c]).dropLast b ((v++[c]).getLastD false)).x=_
  simp only [List.dropLast_concat,List.getLastD_concat,mount,cells]

theorem length : (code.data (data v b c)).length=window v.length := by
  rw [code,Shell.width]
  change (mount (v++[c]).dropLast b ((v++[c]).getLastD false)).width=_
  simp only [List.dropLast_concat,List.getLastD_concat,mount,cells]

theorem prepared : Ready (cells v b c) 196 (script v c) := Mark.waiting _ _

theorem contact : run (cells v b c) 196 (contactAt v.length)=b := by
  have r := Mark.contact (script v c) b
  rwa [size,(geometry _).1] at r

theorem generation :
    let q := clock v true c
    q.x=code.row (data v true c) ∧ q.Enabled FirstMark.prog ∧
    q.Move 2 (Queue.data FirstMark.prog).length (q.row 0) 49 ∧
    q.Mark 2 1 (q.row 49) ∧
    Rightmost (q.row 49) (q.row 33) (contactAt v.length-196) ∧
    run q.x 196 (contactAt v.length)=true := by
  obtain ⟨h,g,a,_⟩ := Mark.generated (script v c)
  rw [Mark.ray,size,(geometry _).1] at a
  refine ⟨?_,Mark.enabled _ _,h,g,a,?_⟩
  · rw [layout]
    simp only [clock,Mark.clock,Mark.Stem.clock,Mark.mount,cells]
  simp only [clock,Mark.clock,Mark.Stem.clock,Mark.mount]
  exact contact v true c

theorem ready : Shell.At (cells v b c) (endAt v.length) 0 (b && (parity v ^^ c)) := by
  have h := deliver (prepared v b c)
  rwa [size,(geometry _).1,(geometry _).2.1,contact,truth] at h

theorem emitted :
    run (cells v b c) (endAt v.length) (feedback v.length)=(b && (parity v ^^ c)) := by
  rw [←(geometry _).2.2.1];exact (ready v b c).2

theorem outcome :
    let x := code.row (data v b c)
    (alarmBit.eventually x ↔ FirstMark.marked [b] ∧ parity (v++[c])=true) ∧
    (Two.alarm.eventually x ↔ FirstMark.marked [b] ∧ parity (v++[c])=true) := by
  rw [layout,Sound.source,join,show parity [c]=c by simp [parity]]
  have g := ready v b c
  exact ⟨(Shell.verdict g).1.trans (iff_of_eq (Bool.and_eq_true _ _)),
    (Two.output g).1.trans (iff_of_eq (Bool.and_eq_true _ _))⟩

end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
