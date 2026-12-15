import Rule30.CompassSieveConsume
import Rule30.Cascade

/-!
One encoder for all three unary fields. Distinct left fields are
distinguished by suitable common continuations already on the input
tape of this one fixed program. No finite-state left summary suffices.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sieve

open Abacus (Word)
open Queue.Station (host prepared)
open Queue.Station.Choice (split back)
open Watched (alarm)
open Watched.Control.Motion.Vault (Ray.Report)

def request (n a b : Nat) := Queue.Station.Choice.field n (Queue.Station.Choice.field a (Queue.Station.Choice.field b []))
def parse (w : Word) :=
  let x := split w
  let y := split x.2
  let z := split y.2
  (x.1,y.1,z.1)

theorem recover (n a b : Nat) : parse (request n a b)=(n,a,b) := by
  simp [parse,request,back]

def code := host table
  (fun w => let (n,a,b) := parse w; tape n a b)
  (fun w => r (parse w).1)
  (fun w => let (n,_,b) := parse w; ticks n b)

theorem encoded (n a b : Nat) : code.row (request n a b)=placed n a b := by
  rw [code,prepared]
  simp only [recover]
  rfl

theorem exact (n a b : Nat) (e : b≤a) (l : a≤n) :
    alarm.eventually (code.row (request n a b)) ↔
      Halts CTS.next CTS.halted (CTS.initial table (tape n a b)) := by
  rw [encoded,detects _ _ _ e l]

theorem time (n a b : Nat) (e : b≤a) (l : a≤n) :
    Ray.Report (code.row (request n a b)) (Queue.Station.due (ticks n b)) (decide (a=b)) := by
  rw [encoded]
  exact reports _ _ _ e l

def drainsOn (w : Word) := Halts CTS.next CTS.halted (CTS.initial table w)

theorem distinguish (n i j : Nat) (d : i<j) (l : j≤n) :
    let u := mask n
    drainsOn (left n u i++right n u i) ∧ ¬drainsOn (left n u j++right n u i) :=
  ⟨(sourceTest n i i _ (active _) (Nat.le_refl _) (by omega)).mpr rfl,
    fun h => (Nat.ne_of_gt d) ((sourceTest n j i _ (active _) (by omega) l).mp h)⟩

theorem noSummary (n : Nat) (f : Word → Fin n) (finish : Fin n → Word → Prop) :
    ¬∀ a b, b≤a → a≤n →
      (finish (f (left n (mask n) a)) (right n (mask n) b) ↔ drainsOn (tape n a b)) := by
  intro g
  obtain ⟨i,j,d,l,h⟩ :=
    Cascade.duplicate n (fun a => (f (left n (mask n) a)).val) (fun _ => Fin.isLt _)
  have e : f (left n (mask n) i)=f (left n (mask n) j) := Fin.ext h
  obtain ⟨x,y⟩ := distinguish n i j d l
  apply y
  apply (g j i (by omega) l).mp
  rw [←e]
  exact (g i i (Nat.le_refl _) (by omega)).mpr x

end Rule30.Rotor.Front.Pair.Compass.Sieve
