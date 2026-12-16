import Rule30.CopperChantSource

/-! The long branch has no pair of highs ten apart, at startup or after any number of complete rewrites. -/
namespace Rule30.Copper.Chant
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat)

set_option maxHeartbeats 3500000 in
private theorem checked :
    ∀i : Fin 48, (test i.val).tape.head?=some true ↔
      i.val=2 ∨ i.val=14 ∨ i.val=30 ∨ i.val=38 := by decide +kernel

theorem pattern (i : Nat) :
    Track.High (root P n false) (K n+i) ↔
      i%48=2 ∨ i%48=14 ∨ i%48=30 ∨ i%48=38 := by
  have a : iterateSource CTS.next (root P n false) (K n+48*(i/48))=calm P :=
    back P n _
  rw [Track.High,show K n+i=K n+48*(i/48)+i%48 by omega,plus,a,
    sameStep _ _ (by omega)]
  exact checked ⟨i%48,by omega⟩

theorem startOnly (i : Nat) (h : i<K n) :
    Track.High (root P n false) i → i=0 ∨ i=8 := by
  have e : (root P n false).tape=extra n := rfl
  rw [Track.High,(Track.Timing.cut (root P n false) i (by rw [e,long];exact h)).2,e]
  intro g
  by_cases a : i<8
  · rw [extra,List.getElem?_append_left (by exact a)] at g
    have w : ∀j : Fin 8,seedTape[j.val]?=some true → j.val=0 := by decide
    exact Or.inl (w ⟨i,a⟩ g)
  rw [extra,List.getElem?_append_right (by exact Nat.le_of_not_gt a),
    show seedTape.length=8 from rfl] at g
  by_cases b : i=8
  · exact Or.inr b
  rw [show i-8=i-9+1 by omega,List.getElem?_cons_succ,List.getElem?_replicate] at g
  split at g <;> contradiction

theorem quiet (i : Nat) : ¬Track.Triple (root P n false) i := by
  rintro ⟨a,b,_⟩
  by_cases h : i<K n
  · have z := startOnly P n _ h a
    have w := startOnly P n _ (by unfold K wait at *;omega : i+10<K n) b
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [pattern] at a
  rw [Nat.add_assoc,pattern] at b
  omega

theorem triple (b : Bool) (i : Nat) :
    Track.Triple (root P n b) i ↔ b=true ∧ i%40=0 := by
  cases b
  · exact iff_of_false (quiet P n i) (fun e => Bool.false_ne_true e.1)
  exact (Track.Latch.triple_iff P i).trans (by simp)

theorem flag (b : Bool) :
    (∃i,Track.Triple (root P n b) i) ↔ b=true :=
  ⟨fun ⟨_,e⟩ => ((triple P n b _).mp e).1,fun e => ⟨0,(triple P n b 0).mpr ⟨e,rfl⟩⟩⟩

end Rule30.Copper.Chant
