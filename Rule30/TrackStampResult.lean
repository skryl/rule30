import Rule30.TrackStampBoundary

/-! Exact cost of the shared appointment. An observer given
only the common tick and a clock period recovers the entire
source word. In particular every input needs a distinct stride. -/
namespace Rule30.TrackStamp
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

open TrackSync (Good table payload index size due computer duration factor)
open Unison (elapsed)

def letters : Word → Word
  | _::b::_::_::_::_::_::_::v => b::letters v
  | _ => []

theorem input (w : Word) : letters (Weave.input w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have s : letters (Weave.input (b::w))=b::letters (Weave.input w) := by cases b <;> rfl
    rw [s,ih]

def read (D s : Nat) := letters (unpack (D/s))

theorem appointment {p : CTS.Program} {w u : Word} {k q s D : Nat} {b : Bool}
    (v : Visit p (Weave.input w) k b u)
    (h : 0<s) (g : s*probe p (Weave.input w) k (2*q)=D) :
    read D s=w := by
  rw [read,←g,Nat.mul_div_cancel_left _ h,v.twice,input]

theorem later {p : CTS.Program} {w u : Word} {k q s D : Nat} {b : Bool}
    (v : Visit p (Weave.input w) k b u) (h : (Weave.input w).length<k)
    (hs : 0<s) (g : s*probe p (Weave.input w) k q=D) :
    read D s=w := by
  rw [read,←g,Nat.mul_div_cancel_left _ hs,v.after h,input]

variable {w z : Word} {h : Nat} {a b : Bool} (n : Nat)

theorem used (g : Good h w b) :
    ∃u,Visit table (Weave.input w) (index h) (!b) u := by
  obtain ⟨u,e⟩ := List.head?_eq_some_iff.mp g.reached
  refine ⟨u,⟨?_,e⟩⟩
  rw [Weave.length,g.1]
  have f := TrackSync.count h
  omega

theorem sync (g : Good h w b) :
    read (due h) (computer h w n).P=w := by
  obtain ⟨u,v⟩ := used g
  apply appointment (q:=0) v (computer h w n).positive
  rw [probe,show 1+4*(2*0)=1 by rfl,Nat.mul_one]
  exact g.appointment n

theorem unique (g : Good h w b) (f : Good h z a)
    (e : (computer h w n).P=(computer h z n).P) : w=z := by
  have m := sync n g
  rw [e,sync n f] at m
  exact m.symm

theorem distinct (g : Good h w b) (f : Good h z a) (e : factor h w=factor h z) :
    w=z := by
  apply unique 0 g f
  change (TrackSync.mount h w 0).P*factor h w=(TrackSync.mount h z 0).P*factor h z
  rw [g.period,f.period,e]

end Rule30.TrackStamp
