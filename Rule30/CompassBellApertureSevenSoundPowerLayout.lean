import Rule30.CompassBellApertureSevenSoundPowerTime

/-! One binary data-bit encoding, literal loaded program,
common size and selected ray per length. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

def feed (w : Bits) :=
  (basis w.length (bracket w)).mount (gain w.length*entry w) (gain w.length*age w)
def clock (w : Bits) :=
  Balance.relocate (Bank.master (feed w).clock (dial w.length) (entry w)) (offset w)
def physical (w : Bits) := view (feed w).physical (offset w)
def initial (w : Bits) := Balance.spread (feed w) radius (space w.length) (offset w)
def widthAt (n : Nat) :=
  (radius-((ref n).tap (site n (maxBracket n))-origin n)).toNat

variable (w : Bits)

theorem loaded : (clock w).Loaded program :=
  Balance.kept (Bank.loaded ((feed w).loaded (equipped w.length)) _ _) _

theorem speed : (clock w).P=period w.length :=
  Bank.rate (feed w).clock (dial w.length) (entry w)

private theorem prepared (q : Shell.Feed) (m e d : Nat) :
    let c := Balance.relocate (Bank.master q.clock m e) d
    c.E=e ∧ c.x=view q.physical d := ⟨rfl,rfl⟩

theorem seed : (clock w).E=entry w ∧ (clock w).x=physical w :=
  prepared (feed w) (dial w.length) (entry w) (offset w)

theorem stepAt : (feed w).t=time w := by
  change (ref w.length).P*(gain w.length*age w)=_
  rw [time,period,Nat.mul_assoc]

theorem tap : (clock w).tap (site w.length (bracket w))=(feed w).ray+533*↑(offset w) := by
  rw [clock,Balance.shiftedTap,Bank.tap]
  rw [show site w.length (bracket w)=(feed w).k from rfl,(feed w).selected]

theorem position :
    (clock w).tap (site w.length (bracket w))+↑(time w)=pin w := by
  rw [tap,Shell.Feed.ray,Shell.Feed.mouth,Shell.Feed.endAt,stepAt,pin]
  unfold Shell.base Shell.distance Tower.Sentry.Canal.site
  omega

theorem fixed : (clock w).tap (site w.length (bracket w))=origin w.length :=
  by have h := position w;have g := geometry w;omega

theorem covered : (initial w).width≤widthAt w.length := by
  rw [initial,Balance.extent,←tap,fixed,widthAt]
  have l : site w.length (bracket w)≤site w.length (maxBracket w.length) := by
    have := atMost w
    unfold trial horizon at this
    unfold site
    omega
  have h : (ref w.length).tap (site w.length (maxBracket w.length))≤
      (ref w.length).tap (site w.length (bracket w)) := by
    rcases Nat.lt_or_eq_of_le l with g|g
    · exact Int.le_of_lt ((ref w.length).decreasing g)
    rw [g];exact Int.le_refl _
  change (radius-((ref w.length).tap (site w.length (bracket w))-origin w.length)).toNat≤_
  omega

def pad (a : Shell.Strip) (n : Nat) (h : a.width≤n) : Shell.Strip where
  x := a.x
  width := n
  left := a.left
  right := fun i l => a.right i (by omega)

def strip (w : Bits) := pad (initial w) (widthAt w.length) (covered w)
def code := Shell.encode strip

theorem encoded : code.row w=physical w := by
  simp only [code,Shell.encoded,strip,pad,initial,Balance.spread,physical]

theorem footprint : (code.data w).length=widthAt w.length := by
  rw [code,Shell.width,strip,pad]

theorem entered : Shell.At (physical w) (time w) (offset w) (signal w) := by
  have h : (ref w.length).row (gain w.length*(entry w+age w))
      ((ref w.length).tap (site w.length (bracket w)))=signal w := by
    rw [signal,master,Bank.tap,Bank.row];rfl
  rw [Nat.mul_add] at h
  have e := Shell.across ((basis w.length (bracket w)).aim
    (e:=gain w.length*entry w) (u:=gain w.length*age w) h) (offset w)
  rw [Nat.zero_add] at e
  rw [←stepAt];exact e

theorem read : run (code.row w) (time w) (pin w)=signal w := by
  rw [encoded];exact (entered w).2

end Rule30.Watched.Control.Seven.Edge.Sound.Population
