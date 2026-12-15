import Rule30.CompassBellCrestSchedule

/-!
The phase is external. It chooses the instants at which ray 11
can authorize an append. The resulting length is sent to the
pulse source with delay equal to its distance in moving rays.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

def width (p : Target) (w : Word) (j : Nat) :=
  (emit p j (Port.Signal.headOne (steps p w j))).length

def board (B : Nat) (d w : Word) := entry d (base B w)

def place (B : Nat) (d w : Word) := current d (base B w)

def reading (B : Nat) (d : Word) (p : Target) (w : Word) (j : Nat) :=
  (emit p j (frame (board B d w) (tick B p w j) 11)).length

def sent (B : Nat) (d : Word) (p : Target) (w : Word) (j : Nat) :=
  tick B p w j+delay d

def wire (B : Nat) (d : Word) (p : Target) (w : Word) (t : Nat) :=
  let j := Odometer.first (fun i => decide (sent B d p w i=t)) t
  if sent B d p w j=t then reading B d p w j else 0

variable (p : Target) (w : Word) (j : Nat)

theorem bounded (b : Bool) : (emit p j b).length≤p.width := by
  cases b
  · exact Nat.zero_le _
  exact p.fits _

theorem fits : width p w j≤p.width := bounded ..

theorem increase (B : Nat) (ne : steps p w j≠[]) :
    top B p w (j+1)=top B p w j+6*width p w j := by
  rw [top,top,steps,width]
  cases e : steps p w j with
  | nil => contradiction
  | cons b u =>
    rw [Port.Signal.one,nextWord,rank,rank,List.length_append,List.length_cons]
    omega

variable {B : Nat} {d w : Word} (s : Ready B d w)
include s

theorem Ready.live (ne : steps p w j≠[]) : reading B d p w j=width p w j := by
  rw [reading,board,entry,←Ruler.add,s.ages p j,launch,width]
  cases e : steps p w j with
  | nil => contradiction
  | cons b u => rw [head,Port.Signal.one]

theorem Ready.spacing : sent B d p w j<tick B p w (j+1) := by
  have a := s.ages p j
  have b := s.ages p (j+1)
  have v := distanceNext B p w j
  have c := s.small j
  unfold sent
  omega

theorem Ready.ordered {i j : Nat} (l : i<j) : sent B d p w i<tick B p w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · rw [e];exact s.spacing p j
    have f := ih (by omega)
    have v := s.spacing p j
    unfold sent at *
    omega

theorem Ready.enoughTime : j≤tick B p w j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have v := s.spacing p j
    unfold sent at *
    omega

theorem Ready.message (ne : steps p w j≠[]) :
    wire B d p w (sent B d p w j)=width p w j := by
  have g := s.enoughTime p j
  have e : Odometer.first (fun i => decide (sent B d p w i=sent B d p w j))
      (sent B d p w j)=j := by
    apply Tally.found (by unfold sent;omega)
    · simp
    intro i hi
    have f := s.ordered p hi
    simp only [decide_eq_false_iff_not]
    unfold sent at *
    omega
  simp only [wire,e,↓reduceIte]
  exact s.live p j ne

omit s in
theorem idle (B : Nat) (d w : Word) (t : Nat) (h : ∀ i, sent B d p w i≠t) :
    wire B d p w t=0 := by
  rw [wire]
  exact if_neg (h _)

theorem Ready.alone {t : Nat} (lo : tick B p w j≤t) (hi : t<tick B p w (j+1))
    (other : t≠sent B d p w j) : wire B d p w t=0 := by
  apply idle
  intro i
  rcases Nat.lt_trichotomy i j with a | rfl | a
  · have f := s.ordered p a
    omega
  · exact Ne.symm other
  by_cases e : i=j+1
  · rw [e]; unfold sent; omega
  have f := s.ordered p (show j+1<i by omega)
  unfold sent at *
  omega

theorem Ready.before {t : Nat} (lo : t<tick B p w 0) : wire B d p w t=0 := by
  apply idle
  intro i
  by_cases e : i=0
  · rw [e]; unfold sent; omega
  have f := s.ordered p (show 0<i by omega)
  unfold sent at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
