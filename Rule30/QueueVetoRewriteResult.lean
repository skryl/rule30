import Rule30.QueueVetoRewriteWrites

/-! The source guard and the stationary stamp agree on the
entire displayed family. The quiet side has no time bound. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Generated (detector)
open Queue.Binary (State Move parse)

variable (b : Bool) (n : Nat)

theorem available (i : Nat) (l : b=true ∨ i≤count n) : live program (input b n) (i+1) := by
  intro j h
  rcases l with rfl|d
  · exact productive n j
  exact alive b n j (by omega)

theorem within (i : Nat) (l : i≤count n) : time false n i≤ticks n := by
  suffices q : ∀ j≤count n,i≤j → time false n i≤time false n j by
    rw [←cost]
    exact q _ (Nat.le_refl _) l
  intro j r h
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rename_i t
    obtain ⟨_,_,u,_,_,e,_⟩ := advance n false t (available false n t (Or.inr (by omega)))
    rw [←e]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

def Rel (s : CTS.Config program) (x : Row) :=
  ∃ b n i,(b=true ∨ i≤count n) ∧ s=current b n i ∧ x=run (start n b) (2*time b n i)

def simulation : Simulation CTS.next marked detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨b,n,i,l,rfl,rfl⟩ h
    cases b
    · have r : i=count n := by
        have m := Nat.le_of_not_lt fun z => retained false n i z h
        simp at l
        omega
      refine ⟨72,?_⟩
      rw [←run_add,r,cost,←date]
      exact (ringing n).1
    exact False.elim (safe n i h)
  advance := by
    intro s x rel h
    obtain ⟨b,n,i,l,p,f⟩ := rel
    rw [p] at h
    obtain ⟨_,_,j,m,_,e,_⟩ := advance n b i (available b n i l)
    have a : b=true ∨ i+1≤count n := by
      cases b with
      | true => exact Or.inl rfl
      | false =>
        have r : i≠count n := fun f => h (f.symm ▸ reached n)
        simp at l
        exact Or.inr (by omega)
    have q : 2*time b n i+2*j=2*time b n (i+1) := by omega
    refine ⟨2*j,by omega,⟨b,n,i+1,a,?_,?_⟩,?_⟩
    · rw [p,current,successor]
    · rw [f,←run_add,q]
    intro v u z
    rw [f,←run_add] at z
    cases b
    · have r := within n (i+1) (by simp at a;omega)
      exact (ringing n).2 _ (by unfold report date;omega) z
    exact forever n _ z

theorem begins : simulation.Rel (first (input b n)) (encoding.row (input b n)) := by
  have h : time b n 0=0 := Nat.sub_self _
  exact ⟨b,n,0,Or.inr (by omega),rfl,by rw [installed,h,Nat.mul_zero,run]⟩

theorem correct : Halts CTS.next CTS.halted (first (input b n)) ↔
    detector.eventually (encoding.row (input b n)) :=
  (agrees b n).symm.trans (simulation.correct (begins b n))


theorem contact :
    let k := count n
    let c := sender n false
    let u := ticks n
    State c (current false n k) u ∧
    parse c 6 (c.row u) k (payload n)=true ∧
    c.tap (rank n)+↑(date n)=31 ∧ c.row u (c.tap (rank n))=false ∧
    marked (current false n k) ∧
    (∀ d,Move c [3,3] (c.row u) d ↔ d=3*2^k) ∧
    detector.fires (run c.x (date n+72)) ∧ (∀ t<date n+72, ¬detector.fires (run c.x t)) := by
  obtain ⟨h,m,q,_,r,_,_⟩ := advance n false (count n) (alive false n)
  rw [cost] at h m r
  have a := raw n false
  rw [generated,show (first (output false n)).tape=payload n from rfl] at m
  refine ⟨h,m,a.1,a.2,reached n,?_,?_⟩
  · have z : q=3*2^(count n) := by
      have u : Move (sender n false) [3,3] ((sender n false).row (ticks n)) (3*2^(count n)) := by
        refine ⟨count n,false,(payload n).tail,?_,?_⟩
        · exact m
        rw [Queue.Binary.wait,if_neg (by decide),show body []=0 from rfl,
          Nat.mul_zero,Nat.add_zero,Queue.Binary.pop,if_neg (by decide),Nat.mul_comm]
      exact ((r _).mp u).symm
    exact fun d => (r d).trans (by rw [z])
  rw [senderRow]
  exact ringing n

end Rule30.QueueVeto.Rewrite
