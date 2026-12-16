import Rule30.CyclicScanHornRepairKeys

/-! Timing and launch labels. A single nick creates a third register state at exactly nine later reads. Erasing a second twin rejoins the unedited register at the next read. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

def virtual : Edit → Phase
  | nick => 1
  | skipTwin _ => 7

def altered (p : Nat) (s : Test) (k : Nat) (i : Phase) :=
  match s with
  | clean _ => i
  | patch e => if k=atPop p e then virtual e else i

def arriving (p : Nat) (s : Test) (k : Nat) := before (key p k) (mode p s k)
def writing (p : Nat) (s : Test) (k : Nat) := afterWrite (key p k) (mode p s k)
def passing (p : Nat) (s : Test) (k : Nat) := altered p s k (writing p s k)
def leaving (p : Nat) (s : Test) (k : Nat) := effect (op 26) (passing p s k)

theorem legal (p k : Nat) : valid (key p k) (key p (k+1))=true := by
  unfold key firstPop date
  repeat' first | rfl | omega | split

theorem injured (p k : Nat) (a : firstPop p<k ∧ k≤firstPop p+9) :
    key p k≠boot ∧ (key p k=fire ↔ k=firstPop p+9) := by
  unfold key firstPop date at *
  rw [if_neg (by omega)]
  split
  · exact ⟨by decide,iff_of_true rfl (by omega)⟩
  split <;> exact ⟨by decide,iff_of_false (by decide) (by omega)⟩

theorem suitable (p k : Nat) (s : Test) :
    allowed (key p k) (key p (k+1)) (mode p s k)=true := by
  rw [allowed,legal,Bool.true_and,decide_eq_true_eq]
  rcases s with b|(_|r)
  · left;cases b <;> intro f <;> contradiction
  · rw [mode];split
    · rename_i h
      have a := injured p k h
      refine Or.inr ⟨a.1,?_⟩
      by_cases z : key p k=fire
      · right
        rw [a.2.mp z]
        exact (recovers p).2
      exact Or.inl z
    exact Or.inl (by intro f;contradiction)
  exact Or.inl (by intro f;contradiction)

theorem nextMode (p k : Nat) (s : Test) (a : ∀e,s=patch e → k≠atPop p e) :
    mode p s (k+1)=reset (key p k) (mode p s k) := by
  rcases s with b|(_|r)
  · cases b <;> rw [reset,if_neg (by rintro ⟨_,h⟩;contradiction)] <;> rfl
  · have v : k≠firstPop p := a nick rfl
    rw [mode,mode,reset]
    by_cases h : firstPop p<k ∧ k≤firstPop p+9
    · simp only [if_pos h,(injured p k h).2,and_true]
      split <;> split <;> first | rfl | omega
    rw [if_neg h,if_neg (by omega),if_neg (by rintro ⟨_,g⟩;contradiction)]
  rw [reset,if_neg (by rintro ⟨_,h⟩;contradiction)]
  rfl

theorem crossing (p k : Nat) (s : Test) :
    back (key p k) (key p (k+1)) (leaving p s k)=arriving p s (k+1) ∧
    (active (op 16) (leaving p s k) ↔ push p s k=flag) := by
  by_cases h : ∃e,s=patch e ∧ k=atPop p e
  · obtain ⟨e,rfl,rfl⟩ := h
    have c := cuts p e
    rw [leaving,passing,altered,if_pos rfl,arriving,push,revise,if_pos rfl,c.1,c.2.1]
    cases e with
    | nick =>
      rw [mode,atPop,if_pos (by omega)]
      decide +kernel
    | skipTwin r =>
      rw [mode]
      exact (by decide +kernel : back fire blank (effect (op 26) 7)=before blank yes ∧
        (active (op 16) (effect (op 26) 7) ↔ []=flag))
  have z : ∀e,s=patch e → k≠atPop p e := fun e f w => h ⟨e,f,w⟩
  have v : passing p s k=writing p s k ∧ push p s k=send (key p k) (mode p s k) := by
    cases s with
    | clean b => exact ⟨rfl,rfl⟩
    | patch e => rw [passing,altered,if_neg (z e rfl),push,revise,if_neg (z e rfl)];exact ⟨rfl,rfl⟩
  rw [leaving,v.1,v.2,writing,arriving,nextMode _ _ _ z]
  exact ⟨returned _ _ _ (suitable _ _ _),sensed _ _⟩

end Rule30.CyclicScan.HornRepair
