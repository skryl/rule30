import Rule30.QueueVetoGeneratedEnd

/-! A simulation of the displayed restricted family up to the
first tape without ones. It uses only genuine unit-stride Binary
moves. Equivalence to eventual exhaustion is proved separately. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat)
open Queue.Binary (State Move parse)
set_option maxRecDepth 4096

theorem available (i : Nat) (l : b=true ∨ i≤count n) : live program (input b n) (i+1) := by
  intro j h
  rcases l with rfl|d
  · exact productive n j
  exact alive b n j (by omega)

theorem within (i : Nat) (l : i≤count n) : time false n i≤date (count n) := by
  suffices q : ∀ j≤count n,i≤j → time false n i≤time false n j by
    rw [←cost]
    exact q _ (Nat.le_refl _) l
  intro j r h
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rename_i t
    obtain ⟨_,_,u,_,_,e,_⟩ := advance false n t (available false n t (Or.inr (by omega)))
    rw [←e]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

def Rel (s : CTS.Config program) (x : Row) :=
  ∃ b n i,(b=true ∨ i≤count n) ∧ s=current b n i ∧ x=run (start (count n) b) (time b n i)

def simulation : Simulation CTS.next draining detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨b,n,i,l,rfl,rfl⟩ h
    cases b
    · have r : i=count n := by
        have m := Nat.le_of_not_lt fun z => retained false n i z h
        simp at l
        omega
      refine ⟨72,?_⟩
      rw [←run_add,r,cost]
      exact (ringing _).1
    exact False.elim (safe n i h)
  advance := by
    rintro _ _ ⟨b,n,i,l,rfl,rfl⟩ h
    obtain ⟨_,_,j,m,_,e,_⟩ := advance b n i (available b n i l)
    have a : b=true ∨ i+1≤count n := by
      cases b with
      | true => exact Or.inl rfl
      | false =>
        have r : i≠count n := fun f => h (f.symm ▸ reached n)
        simp at l
        exact Or.inr (by omega)
    refine ⟨j,m,⟨b,n,i+1,a,?_,?_⟩,?_⟩
    · rw [current,successor]
    · rw [←run_add,e]
    intro v u z
    rw [←run_add] at z
    cases b
    · have r := within n (i+1) (by simp at a;omega)
      exact (ringing _).2 _ (by unfold report;omega) z
    exact forever _ _ z

theorem begins : simulation.Rel (first (input b n)) (encoding.row (input b n)) := by
  have h : time b n 0=0 := Nat.sub_self _
  exact ⟨b,n,0,Or.inr (by omega),rfl,by rw [installed,h];rfl⟩

theorem correct : Halts CTS.next CTS.halted (first (input b n)) ↔
    detector.eventually (encoding.row (input b n)) :=
  (agrees b n).symm.trans (simulation.correct (begins b n))

theorem contact :
    let k := count n
    let c := sender false n
    let u := date k
    State c (current false n k) u ∧
    parse c 303 (c.row u) k (zeros 100)=true ∧
    c.tap (k+1)+↑u=31 ∧ c.row u (c.tap (k+1))=false ∧
    (current false n k).tape.head?=some false ∧
    (∀ d,Move c [3,300,0] (c.row u) d ↔ d=3*2^k) ∧
    detector.fires (run c.x (u+72)) ∧ (∀ t<u+72, ¬detector.fires (run c.x t)) := by
  obtain ⟨h,m,q,_,r,_,_⟩ := advance false n (count n) (alive false n)
  rw [cost] at h m r
  have a := raw (count n) false (age 0 (input false n))
  refine ⟨h,?_,a.1,a.2,head false n,?_,ringing _⟩
  · rw [generated] at m
    exact m
  have z : q=3*2^(count n) := by
    have u : Queue.Binary.Move (sender false n) [3,300,0]
        ((sender false n).row (date (count n))) (3*2^(count n)) := by
      refine ⟨count n,false,List.replicate 299 false,?_,?_⟩
      · rw [generated] at m
        exact m
      rw [Queue.Binary.wait,if_neg (by decide),show body []=0 from rfl,
        Nat.mul_zero,Nat.add_zero,Queue.Binary.pop,if_neg (by decide),Nat.mul_comm]
    exact ((r _).mp u).symm
  exact fun d => (r d).trans (by rw [z])

end Rule30.QueueVeto.Generated
