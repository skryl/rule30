import Rule30.CompassBellCrestClimbDirect

/-!
The signed walk action from Rise is preserved at both aligned
phases. A complete segment contributes exactly one marker and
either reports or resets the phase to zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Rise (expand parity weight)

def signs (w : Word) := w.map some
def closed (w : Word) := signs w ++ [E]

private theorem step (p b : Bool) :
    tailAt (phase p) (some b)=phase (!p) ∧
    (atOne (phase p) (some b)).val%7≠3 ∧
    copies (atOne (phase p) (some b))=signs (List.replicate (Rise.copies p b) b) := by
  cases p <;> cases b <;> decide

theorem walk (p : Bool) (w : Word) :
    finalPhase (phase p) (signs w)=phase (parity p w) ∧
    markers (hits (phase p) (signs w))=[] ∧
    output (phase p) (signs w)=signs (expand p w) := by
  induction w generalizing p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨a,v,t⟩ := step p b
    obtain ⟨l,r,g⟩ := ih (!p)
    rw [show signs (b::w)=some b::signs w from rfl,finalPhase,a,l,parity,hits,a,
      markers,List.filter_cons,if_neg (by simpa using v)]
    refine ⟨rfl,r,?_⟩
    rw [output,hits,a,writes,List.flatMap_cons,t,expand,
      show ∀ u v, signs (u++v)=signs u++signs v from fun _ _ => List.map_append,←g]
    rfl

theorem safe (p : Bool) (w : Word) : No (phase p) (signs w) := by
  rw [No,←marker,(walk p w).2.1];simp

private theorem gate (p : Bool) :
    finalPhase (phase p) [E]=phase p ∧
    (markers (hits (phase p) [E])).length=1 ∧
    (No (phase p) [E] ↔ p=false) ∧
    (p=false → output (phase p) [E]=[E]) := by
  cases p <;> unfold No <;> decide

theorem complete (p : Bool) (w : Word) :
    finalPhase (phase p) (closed w)=phase (parity p w) ∧
    (markers (hits (phase p) (closed w))).length=1 ∧
    (No (phase p) (closed w) ↔ parity p w=false) ∧
    (parity p w=false → output (phase p) (closed w)=closed (expand p w)) := by
  obtain ⟨a,v,t⟩ := walk p w
  have g := gate (parity p w)
  rw [closed,finalAppend,a,markerAppend,a,v,List.nil_append,noAppend,
    and_iff_right (safe p w),a,outputAppend,t,a]
  exact ⟨g.1,g.2.1,g.2.2.1,fun h => by rw [g.2.2.2 h];rfl⟩

theorem divided (w : Word) (h : parity false w=false) :
    weight (expand false w)=5*weight w/2 := by
  have g := Rise.transport false w
  rw [h] at g
  simp only [Bool.toNat_false,Int.natCast_zero] at g
  omega

theorem even (w : Word) :
    parity false w=false ↔ weight w%2=0 := by
  have g := Rise.odd false w
  cases a : parity false w <;> rw [a] at g <;> simp at * <;> omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
