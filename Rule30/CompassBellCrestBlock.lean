import Rule30.CompassBellCrestCredit

/-!
Each block starts with zero credit. No report precedes the pending
opening if the current tape is not the terminal singleton. A long
append can cross many record levels, spending each of its credits
exactly once.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

def Safe (B : Nat) (d : Word) (p : Target) (w : Word) (j : Nat) :=
  credit B d p w (tick B p w j)=0 ∧
  ∀ t<tick B p w j, ¬alarm B d p w t

variable {B : Nat} {d w : Word} (s : Ready B d w) (p : Target) (j : Nat)
include s

theorem Ready.init : Safe B d p w 0 := by
  refine ⟨?_,fun t ht a => s.clear p ht a.2⟩
  suffices ∀ n, n≤tick B p w 0 → credit B d p w n=0 from this _ (Nat.le_refl _)
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [still (s.clear p ht) (s.before p ht)]
    exact ih (by omega)

variable (ne : steps p w j≠[]) (non : ¬last p w j)
  (old : credit B d p w (tick B p w j)=0)
include ne non old

theorem Ready.unloaded {t : Nat} (lo : tick B p w j≤t) (hi : t≤sent B d p w j) :
    credit B d p w t=0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases e : tick B p w j=t+1
    · rw [←e,old]
    have l : tick B p w j≤t := by omega
    have a := (s.waiting p j ne non l (by omega)).2
    have h := s.spacing p j
    rw [still a (s.alone p j l (by omega) (by omega))]
    exact ih l (by omega)

theorem Ready.issued :
    credit B d p w (sent B d p w j+1)+band B w (sent B d p w j+1)=top B p w (j+1) := by
  have lo : tick B p w j≤sent B d p w j := Nat.le_add_right _ _
  obtain ⟨f,m⟩ := s.waiting p j ne non lo (Nat.le_refl _)
  have z := (s.step (sent B d p w j)).resolve_left (fun a => m a.1)
  have g := Crest.Scan.fits p w j
  rw [chargeAt m,s.unloaded p j ne non old lo (Nat.le_refl _),s.message p j ne,
    z.2,f,increase p w j B ne]
  omega

variable (pending : steps p w (j+1)≠[])
include pending

omit ne non old in
theorem Ready.rankLimit {t : Nat} (lo : sent B d p w j<t) (hi : t≤tick B p w (j+1)) :
    band B w t≤top B p w (j+1) := by
  have h := (major B p w (j+1) pending).2.1
  have v := s.ages p (j+1)
  exact upperBand (by omega) (by omega)

theorem Ready.balanceAt {t : Nat} (lo : sent B d p w j<t) (hi : t≤tick B p w (j+1)) :
    credit B d p w t+band B w t=top B p w (j+1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : sent B d p w j=t
    · rw [←e];exact s.issued p j ne non old
    have g := ih (by omega) (by omega)
    have b := s.rankLimit p j pending lo hi
    rcases s.step t with ⟨a,l⟩ | ⟨a,l⟩
    · rw [debit a]
      omega
    have l0 : tick B p w j≤sent B d p w j := Nat.le_add_right _ _
    rw [still a (s.alone p j (by omega) hi (by omega))]
    omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
