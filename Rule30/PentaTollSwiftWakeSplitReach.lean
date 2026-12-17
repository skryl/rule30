import Rule30.PentaTollSwiftWakeSplitStored

/-!
The changed writes reach storage outside any fixed input width.
This statement combines the one-cell sum difference, the fixed
continuous alarm of the original array, and higher writes on the
same two evolutions measured from their common western edge.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
open Clock Carrier CounterSpread
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {x : Row} {n j : Nat}

theorem farther (r : Root x) (h : Tap x (2^n) j) : n<j := by
  induction n generalizing j with
  | zero => exact h.pos
  | succ n ih =>
    obtain ⟨k,v⟩ := r.clocks (Nat.two_pow_pos n)
    have l := v.before h (by rw [Nat.pow_succ,←Nat.mul_two];exact Nat.dvd_refl _)
    have := ih v
    omega

theorem outside (w : List Inputs) (a b : Bool) (i : Int) (l : -base w<i) :
    row w a b i=false := bound _ _ (Or.inr (by omega))

theorem paired (w : List Inputs) (t : Nat) :
    (¬(pulse (word w false true) t ↔ pulse (word w true true) t)) ↔
    t=whenAt w.length := by
  have l : (word w false true).set w.length (gate false true).toggle=word w true true := by
    unfold word
    induction w with
    | nil => rfl
    | cons p w ih =>
      rw [List.length_cons,List.cons_append,List.set_cons_succ,List.cons_append,ih]
  have e := pulseEffect (last w false true) t
  rw [l] at e
  simpa [gate] using e

theorem remote (w : List Inputs) (n : Nat) :
    let x := row w false true
    let y := row w true true
    let p := 2^(n+1)
    ∃ j k,n<j ∧ n<k ∧ Tap x p j ∧ Tap y p k ∧
      Recurs x y p j k (max 2 (max ((j-1)*p) ((k-1)*p))) := by
  obtain ⟨j,k,h,g,e⟩ := (enabled w n).2
  have u := farther (rooted w _ _) h
  have v := farther (rooted w _ _) g
  exact ⟨j,k,by omega,by omega,h,g,e⟩

theorem beyond (w : List Inputs) (n : Nat) :
    let x := row w false true
    let y := row w true true
    let p := 2^(12*w.length+11+n)
    ∃ j k,n<j ∧ n<k ∧ x j=false ∧ y k=false ∧ Tap x p j ∧ Tap y p k ∧
      Recurs x y p j k (max 2 (max ((j-1)*p) ((k-1)*p))) := by
  obtain ⟨j,k,l,u,h,g,e⟩ := remote w (12*w.length+10+n)
  rw [show 12*w.length+10+n+1=12*w.length+11+n by omega] at h g e
  exact ⟨j,k,by omega,by omega,outside _ _ _ _ (by unfold base;omega),
    outside _ _ _ _ (by unfold base;omega),h,g,e⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
