import Rule30.GridWireStore

/-!
A limitation of late listeners on the same data path. The first
announcement is essential. Any requested finite pattern on site 1
can be forced arbitrarily late by a finite tail, even when the gate
is required to reject. The tail in this negative result is only a
counterexample, never part of the gate construction.
-/
namespace Rule30.Grid.Wire.Stream
open Peres (Data)

def ends (w : Digits) (n : Nat) := ∀ i≥n,w i=false

theorem arbitrary (m : Nat) (p : Data) (s n : Nat) (z : Digits) :
    ∃ w,ends w (s+n) ∧
      ∀ j<n,run (install m p w) (beginTime m+s+j+1) 1=z j := by
  induction n with
  | zero => exact ⟨fun _ => false,fun _ _ => rfl,fun j l => by omega⟩
  | succ n ih =>
    obtain ⟨w,e,h⟩ := ih
    by_cases q : run (install m p w) (beginTime m+s+n+1) 1=z n
    · refine ⟨w,fun i l => e i (by omega),?_⟩
      intro j l
      by_cases d : j=n
      · rw [d,q]
      exact h j (by omega)
    let v := Head.flip w (s+n)
    have f := every m p (Head.flipped w (s+n))
    dsimp only at f
    rw [←Nat.add_assoc] at f
    refine ⟨v,?_,?_⟩
    · intro i l
      rw [show v i=w i by simp [v,Head.flip,show i≠s+n by omega],e i (by omega)]
    intro j l
    by_cases d : j=n
    · rw [d]
      exact (show ∀ a b c : Bool,a≠b → a≠c → b=c by decide) _ _ _ f.2.1 q
    exact (f.1 _ (by omega)).symm.trans (h _ (by omega))

/-- No fixed finite single-column pattern is sufficient as an
unframed positive detector over all allowed tails. -/
theorem late_false (m u n : Nat) (z : Digits) :
    let p : Data := ⟨false,false,false⟩
    ∃ w,ends w (u+n) ∧ ¬Peres.alarm (install m p w) ∧
      ∃ t≥u,∀ j<n,run (install m p w) (t+j) 1=z j := by
  let p : Data := ⟨false,false,false⟩
  obtain ⟨w,e,h⟩ := arbitrary m p u n z
  refine ⟨w,e,?_,beginTime m+u+1,by omega,?_⟩
  · rw [install,Peres.result (Peres.literal _ _ _).1]
    decide
  intro j l
  rw [show beginTime m+u+1+j=beginTime m+u+j+1 by omega]
  exact h j l

theorem unframed :
    let x := install 0 ⟨false,false,false⟩ (fun _ => false)
    ¬Peres.alarm x ∧ Peres.high x 12 ∧ run x 16 1=true := by
  dsimp only
  constructor
  · rw [install,Peres.result (Peres.literal _ _ _).1]
    decide
  let x := install 0 ⟨false,false,false⟩ (fun _ => false)
  have strip : HiddenTile.Strip x (-15) 33 541099266 := by
    have d : ∀ i : Fin 33,install 0 ⟨false,false,false⟩ (fun _ => false)
        (-15+↑i.val)=(541099266:Nat).testBit i.val := by decide +kernel
    exact fun i l => d ⟨i,l⟩
  exact ⟨⟨(DelayWord.Receiver.cone strip 12 4 (by decide)).trans (by decide),
    (DelayWord.Receiver.cone strip 13 3 (by decide)).trans (by decide)⟩,
    (DelayWord.Receiver.cone strip 16 0 (by decide)).trans (by decide)⟩

end Rule30.Grid.Wire.Stream
