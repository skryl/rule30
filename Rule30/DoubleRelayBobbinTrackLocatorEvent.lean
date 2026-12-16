import Rule30.DoubleRelayBobbinTrackLocatorQueue
import Rule30.DoubleRelayBobbinTrackOriginLatch

/-! On the fixed eight-rule latch the survey eventually segments the physical trajectory on every ordinary tick. The test makes no calls to a supplied command reader. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

/-- An ordinary tick contains at most one possible command. Compute
its rank from the low octal digits of the strobe count. -/
def rank (p : CTS.Program) (t : Nat) := Origin.index (t/(Queue.panel p).P)

/-- Finite external check of the source state at that rank and
the physical appointment of the nine moving samples. -/
def verify (p : CTS.Program) (w : Word) (t : Nat) : Bool :=
  let n := rank p t
  decide (n%8=0) &&
    decide (Queue.stamp p w+t=Origin.age p Origin.singleton n) &&
    decide ((iterateSource CTS.next (CTS.initial p w) n).tape=Origin.singleton)

def present (p : CTS.Program) (w : Word) (t : Nat) :=
  ∃n,Contact.sensor (Queue.data p).length ((Queue.code p).row w) n t

variable {p : CTS.Program} {w : Word} {s t B n : Nat}

theorem at_rank (q : p.size=8)
    (h : Contact.sensor (Queue.data p).length ((Queue.code p).row w) n t) :
    rank p t=n :=
  (Origin.current (p:=p) (w:=w) h q).1.strobes.read.1

theorem checked (q : p.size=8) : verify p w t=true ↔ present p w t := by
  rw [verify]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨z,e⟩,g⟩
    obtain ⟨u,o⟩ := Contact.opens (p:=p) (w:=w) (n:=rank p t) (by
      rw [CTS.halted,g];exact (by decide : Origin.singleton≠[]))
    have d := Origin.date_iff.mp (Origin.opening o)
    rw [g] at d
    have : u=t := Nat.add_left_cancel (d.trans e.symm)
    subst u
    exact ⟨_,z,by rw [←q];exact o,(o.inspect Origin.singleton).mpr g⟩
  rintro ⟨i,h⟩
  rw [at_rank q h]
  have o : Contact.Open p.size (Queue.data p).length ((Queue.code p).row w) i t := by
    rw [q];exact h.2.1
  exact ⟨⟨h.1,Origin.date_iff.mp (Origin.current h q).1⟩,(o.inspect _).mp h.2.2⟩

/-- Run the same rule on every nonempty finite recording. A missing
or ambiguous survey suppresses the report. -/
def alarm (p : CTS.Program) (r : Samples) : Bool :=
  match read p r with
  | none => false
  | some (w,s) => verify p w (s+(r.length-1))

theorem confident (q : p.size=8) (l : westSpan p w s≤B)
    (h : alarm p (tape p w s B)=true) :
    present p w (s+B) := by
  rw [alarm] at h
  split at h
  · contradiction
  next y t e =>
    have d := precise l e
    have f : y=w := congrArg Prod.fst d
    have g : t=s := congrArg Prod.snd d
    rw [f,g,length,Nat.add_sub_cancel] at h
    exact (checked q).mp h

theorem actual (q : p.size=8) (l : budget (westSpan p w s)≤B) :
    alarm p (tape p w s B)=true ↔ present p w (s+B) := by
  rw [alarm,complete l,length,Nat.add_sub_cancel]
  exact checked q

end Rule30.DoubleRelay.Bobbin.Track.Locator
