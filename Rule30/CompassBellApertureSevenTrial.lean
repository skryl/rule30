import Rule30.CompassBellApertureSevenRun
import Rule30.WatchedSwitch

/-!
A one-cell diagnostic at any of the regenerated requests. Toggling
the veto changes whether the next 21 ticks include a report. Only
the diagnostic copy is edited.
-/
namespace Rule30.Watched.Control.Seven

def quiet (s : Row) := ∀ j : Nat, j≤21 → ¬alarm.fires (run s j)

theorem noEarly {x : Nat} (h : Ready x) : ∀ j<21, ¬alarm.fires (run (row x) j) := by
  cases b : accept x with
  | true => exact (hit h b).2
  | false =>
    obtain ⟨e,g⟩ := miss h b
    cases c : accept (update x) with
    | true => exact fun j l => (g.completes (hit e c)).2 j (by omega)
    | false =>
      obtain ⟨d,q⟩ := miss e c
      exact ((g.trans q).trans (pulse d.low)).silent

theorem delay {x : Nat} (h : Ready x) (a : accept x=false) : quiet (row x) := by
  obtain ⟨e,g⟩ := miss h a
  intro j hj
  by_cases b : j<7
  · exact g.silent j b
  rw [show j=7+(j-7) by omega,run_add,g.eq]
  exact noEarly e _ (by omega)

def edited (x : Nat) := x ^^^ 2^11

theorem change (x : Nat) : row (edited x)=flip (row x) 12 := by
  funext j
  rw [flip,row,row]
  by_cases h : 1≤j
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,j=1+↑k := ⟨(j-1).toNat,by omega⟩
    rw [right,right,edited,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases b : k=11
    · subst k;rw [if_pos (by decide)];simp
    rw [if_neg (by omega)]
    simp [b,Ne.symm b]
  rw [if_neg (by omega),left _ _ (by omega),left _ _ (by omega)]

theorem intervene {x : Nat} (h : Ready x) (r : request x=true) :
    if veto x then quiet (row x) ∧ First (flip (row x) 12) 21
    else First (row x) 21 ∧ quiet (flip (row x) 12) := by
  have z : Match (edited x) x 11 := by
    intro j hj
    rw [edited,Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]
  have t : Ready (edited x) := z.clip.trans h
  have b : accept (edited x)=veto x := by
    have e : request (edited x)=request x := by
      simp [request,edited,Nat.testBit_xor,show (2048:Nat).testBit 12=false by decide,
        show (2048:Nat).testBit 13=false by decide]
    rw [accept,e,r,Bool.true_and,veto,veto,edited,Nat.testBit_xor,Nat.testBit_two_pow]
    simp
  rw [←change]
  cases c : veto x <;> rw [c] at b
  · exact ⟨hit h (by rw [accept,r,c];rfl),delay t b⟩
  exact ⟨delay h (by rw [accept,r,c];rfl),hit t b⟩

theorem diagnostic {x k : Nat} (h : Ready x) (quietBefore : ∀ j<k, accept (current x j)=false)
    (a : request (current x k)=true) :
    let s := run (row x) (7*k)
    if s 12 then quiet s ∧ First (flip s 12) 21
    else First s 21 ∧ quiet (flip s 12) := by
  obtain ⟨e,g⟩ := revisit h k quietBefore
  dsimp only
  rw [g.eq,←(sites _).1]
  exact intervene e a

theorem growth {x i : Nat} (h : Top x i) (n : Nat) :
    Top (current x n) (i+7*n) := by
  induction n generalizing x i with
  | zero => exact h
  | succ n ih =>
    have a : Top (update x) (i+7) :=
      (((((((h.tick false).tick true).tick true).tick true).tick true).tick true).tick true)
    rw [show i+7*(n+1)=i+7+7*n by omega]
    exact ih a

end Rule30.Watched.Control.Seven
