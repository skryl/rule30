import Rule30.CopperGuardBeaconSlots

/-!
Two high visits separated by twelve commands imply genuine
termination with no arming delay, phase test or rank label in
the detector. The intervening eleven visits are low.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program halted)
open Pulse (Word)
open Queue.Flare.Focus.Path (live state)
open GuardSentinel (key socket input)

variable (p : Program) (w : Word)

def Pair (k u v : Nat) :=
  Visit p w k u ∧ high p w k u ∧ Visit p w (k+12) v ∧ high p w (k+12) v

def seen := ∃ k u v, Pair p w k u v

theorem last {k u : Nat} (a : Visit p w k u) (h : fires p w k u)
    {j v : Nat} (g : Visit p w j v) : j≤k := by
  obtain ⟨i,rfl,e⟩ := (marked p w a).mp h
  apply Nat.le_of_not_gt
  intro b
  apply (authentic p w g).1 _ b
  change (state (socket p w).prog (input p w) (key p w i)).tape=[]
  rw [GuardSentinel.content,show (state p w i).tape=[] from e]
  rfl

theorem final {k u v : Nat} (a : Pair p w k u v) : fires p w (k+12) v := by
  obtain ⟨x,b,y,c⟩ := a
  by_cases g : k+12<key p w 0
  · have := upperHalf p w y g c
    have := upperHalf p w x (by omega) b
    omega
  rcases later p w y (by omega) c with l|l
  · exact ⟨l,c⟩
  have z := last p w x ⟨by omega,b⟩ y
  omega

theorem sound (h : seen p w) : Halts CTS.next halted (CTS.initial p w) := by
  obtain ⟨k,u,v,a⟩ := h
  exact (criterion p w).mp ⟨_,_,a.2.2.1,final p w a⟩

theorem lone {k j u v s t : Nat} (a : Pair p w k u v) (b : Pair p w j s t) :
    k=j ∧ u=s ∧ v=t := by
  obtain ⟨g,rfl⟩ := unique p w a.2.2.1 (final p w a) b.2.2.1 (final p w b)
  obtain rfl : k=j := by omega
  exact ⟨rfl,(authentic p w a.1).2.trans (authentic p w b.1).2.symm,rfl⟩

theorem silentGap {k u v : Nat} (a : Pair p w k u v) {j t : Nat}
    (l : k<j) (r : j<k+12) (h : Visit p w j t) :
    ¬high p w j t := by
  obtain ⟨i,e,g⟩ := (marked p w a.2.2.1).mp (final p w a)
  have b := keyLaw p w i
  have x : i≠0 := by
    intro z
    rw [z] at e
    have q := upperHalf p w a.1 (by omega) a.2.1
    have := (keyLaw p w 0).2
    omega
  intro y
  have := later p w h (by omega) y
  omega

end Rule30.Copper.GuardBeacon
