import Rule30.CompassSealDecode

/-!
Absolute positions of both edges determine the initial index
and the present index. Only the row being tested is used. An
edge is a half-line predicate, so the test is nonlocal.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal

open Pulse (Word)
open Plan (Target)
open Center (Edge)
open Beam (Front)

def left (s t : Nat) : Int := -2*↑(32*s+1:Nat)-t
def right (t : Nat) : Int := 6+t

def origin (l r : Int) := (4-l-r).toNat/64
def span (l r : Int) := (r-l-8).toNat

def accept (l r : Int) :=
  (span l r%64 == 2) && verify (origin l r) (span l r/64)

def observe (x : Row) (l r : Int) :=
  accept l r && x (r+3)

def Entry (x : Row) := ∃ l r, Edge x l ∧ Front x r ∧ accept l r=true

def Alarm (x : Row) := ∃ l r, Edge x l ∧ Front x r ∧ observe x l r=true

variable (p : Target) (w : Word) (t : Nat)

theorem board : Bell.input p w=HeadPilot.live (initial p w) := by
  rw [Bell.input,Bell.install,Bell.encoded,Bell.row]
  rfl

theorem leftAt : Edge (run (Bell.input p w) t) (left (initial p w) t) := by
  rw [board]
  exact (Beam.edge _).after _

theorem rightAt : Front (run (Bell.input p w) t) (right t) := by
  rw [board]
  exact Beam.moves (Beam.present _) _

theorem only {x : Row} {i j : Int} (a : Edge x i) (b : Edge x j) : i=j := by
  rcases Int.lt_trichotomy i j with h|h|h
  · have g := b.2 _ h
    rw [a.1] at g;contradiction
  · exact h
  have g := a.2 _ h
  rw [b.1] at g;contradiction

theorem entry :
    Entry (run (Bell.input p w) t) ↔ accept (left (initial p w) t) (right t)=true := by
  constructor
  · rintro ⟨l,r,a,b,h⟩
    rw [only a (leftAt ..),Rightmost.unique b (rightAt ..)] at h
    exact h
  exact fun h => ⟨_,_,leftAt ..,rightAt ..,h⟩

theorem alarm :
    Alarm (run (Bell.input p w) t) ↔
      Entry (run (Bell.input p w) t) ∧ run (Bell.input p w) t (right t+3)=true := by
  rw [entry]
  constructor
  · rintro ⟨l,r,a,b,h⟩
    rw [only a (leftAt ..),Rightmost.unique b (rightAt ..),observe,Bool.and_eq_true] at h
    exact h
  exact fun h => ⟨_,_,leftAt ..,rightAt ..,by rw [observe,Bool.and_eq_true];exact h⟩

theorem original (s : Nat) : origin (left s t) (right t)=s := by
  unfold origin left right
  omega

theorem width (s : Nat) : span (left s t) (right t)=64*s+2*t := by
  unfold span left right
  omega

theorem aligned (s e : Nat) (v : s≤e) :
    ((64*s+2*t)%64=2 ∧ (64*s+2*t)/64=e) ↔ t=32*(e-s)+1 := by
  omega

theorem when :
    Entry (run (Bell.input p w) t) ↔
      ∃ u v, check p 0 w u v=true ∧ t=date p w u v := by
  rw [entry,accept,Bool.and_eq_true,beq_iff_eq,original,width,verified]
  constructor
  · rintro ⟨f,u,v,g,h⟩
    exact ⟨u,v,h,(aligned t _ _ (reachable h)).mp ⟨f,g⟩⟩
  rintro ⟨u,v,h,g⟩
  have y := (aligned t _ _ (reachable h)).mpr g
  exact ⟨y.1,u,v,y.2,h⟩

end Rule30.Rotor.Front.Pair.Compass.Seal
