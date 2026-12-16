import Rule30.TagRelayApexLampDrop

/-! Moving a whole experiment down a blank delay line. Agreement of
two initial rows on a right half line implies agreement in its cone,
even for arbitrary replacements of the pin at later visits. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Live
open Serial (Edits)
set_option Elab.async false

def callAt (n : Nat) := 662650+Retry.tick n

theorem zero (x : Row) (e : Edits) : runWith x e 0=x := by
  rw [runWith,if_pos (by decide),run]

theorem rest (x : Row) (e : Edits) (t : Nat) (h : ∀n,t+1≠callAt n) :
    runWith x e (t+1)=Rule30.step (runWith x e t) := by
  by_cases u : t+1<662650
  · rw [runWith,if_pos u,runWith,if_pos (by omega),run]
  by_cases p : t+1=662650
  · rw [p,←Nat.add_zero 662650,later,runWith,if_pos (by omega),show t=662649 by omega]
    change source x=Rule30.step (run x 662649)
    rw [source,run]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 662650≤t by omega)
  rw [Nat.add_assoc,later,later]
  funext k
  apply Classical.byContradiction
  intro l
  obtain ⟨n,a,_⟩ := (transition _ _ _ _).mp l
  exact h n (by unfold callAt;omega)

theorem transmitted (x : Row) (e : Edits) (n : Nat) :
    Rule30.step (runWith x e (callAt n-1))=run (Serial.frame (source x) e n) 440031 := by
  rw [show callAt n-1=662650+(541959*n+440030) by unfold callAt Retry.tick;omega,
      later,before _ _ _ _ (by decide)]
  exact (show run (Serial.frame (source x) e n) 440031=_ by rw [run]).symm

theorem written (x : Row) (e : Edits) (n : Nat) (j : Int) :
    runWith x e (callAt n) j=
      let y := Rule30.step (runWith x e (callAt n-1))
      if j=42512 then (e n).getD (y j) else y j := by
  rw [transmitted,callAt,later,←Nat.add_zero (Retry.tick n),suffix _ _ _ _ (by decide),run]
  by_cases p : j=42512
  · subst j
    simp only [Serial.applyAt,Serial.read,Pin.write,replace,if_pos]
  simp only [Serial.applyAt,Pin.write,replace,if_neg p]

theorem sample (x : Row) (e : Edits) (n : Nat) :
    runWith x e (callAt n) 42512=Retry.delivered (source x) e n := by
  rw [callAt,later,Lamp.sample]

theorem same_cone {x y : Row} {u : Int} (g : ∀j : Int,u≤j → x j=y j)
    (e : Edits) (t : Nat) (j : Int) (l : u+↑t≤j) :
    runWith x e t j=runWith y e t j := by
  induction t generalizing j with
  | zero => rw [zero,zero,g _ (by omega)]
  | succ t ih =>
    have p : Rule30.step (runWith x e t) j=Rule30.step (runWith y e t) j := by
      rw [Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    by_cases a : ∃n,t+1=callAt n
    · obtain ⟨n,v⟩ := a
      rw [v,written,written,show callAt n-1=t by omega]
      simp only [p]
    have k : ∀n,t+1≠callAt n := fun n h => a ⟨n,h⟩
    rw [rest x e _ k,rest y e _ k,p]

theorem trace_cone {x y : Row} {u : Int} (g : ∀j : Int,u≤j → x j=y j)
    (e : Edits) (t : Nat) (j : Int) (l : u+↑t≤j) :
    trace x e t j=trace y e t j := by
  induction t generalizing j with
  | zero => exact g _ (by omega)
  | succ t ih =>
    have p : Rule30.step (trace x e t) j=Rule30.step (trace y e t) j := by
      rw [Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    have a (n : Nat) (v : t+1=Retry.tick n) (z : Row) :
        trace z e (t+1) j=(if j=42512 then (e n).getD (Rule30.step (trace z e t) j)
          else Rule30.step (trace z e t) j) := by
      have q : Rule30.step (trace z e t)=run (Serial.frame z e n) 440031 := by
        rw [show t=541959*n+440030 by unfold Retry.tick at v;omega,before _ _ _ _ (by decide)]
        exact (show run (Serial.frame z e n) 440031=_ by rw [run]).symm
      rw [q,v,←Nat.add_zero (Retry.tick n),suffix _ _ _ _ (by decide),run]
      by_cases h : j=42512
      · subst j
        simp only [Serial.applyAt,Serial.read,Pin.write,replace,if_pos]
      simp only [Serial.applyAt,Pin.write,replace,if_neg h]
    by_cases b : ∃n,t+1=Retry.tick n
    · obtain ⟨n,v⟩ := b
      rw [a _ v,a _ v,p]
    have k (z : Row) : trace z e (t+1) j=Rule30.step (trace z e t) j := by
      apply Classical.byContradiction
      intro v
      obtain ⟨n,f,_⟩ := (transition _ _ _ _).mp v
      exact b ⟨n,f⟩
    rw [k,k,p]

end Rule30.TagRelay.Apex.Pin.Lamp.Live
