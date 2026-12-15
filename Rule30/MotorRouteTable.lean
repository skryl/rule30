import Rule30.MotorRouteReturn

/-! Check the whole interval after the stored NAND, including the passes
after a failed reset. A failed reset alone does not diagnose halting. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Route

set_option exponentiation.threshold 512

/-- Read the seven low cells after n live passes. 128 marks an earlier turn. -/
private def inspect (w : Nat) : Nat → Nat
  | 0 => w%128
  | n+1 => if trigger w then 128 else inspect (advance w) n

private theorem valid {w n : Nat} (h : inspect w n<128) :
    live w n ∧ word w n%128=inspect w n := by
  induction n generalizing w with
  | zero => exact ⟨by intro k hk;omega,rfl⟩
  | succ n ih =>
    cases e : trigger w with
    | true => rw [inspect,e] at h;exact False.elim (Nat.lt_irrefl _ h)
    | false =>
      rw [inspect,e] at h ⊢
      obtain ⟨l,r⟩ := ih h
      refine ⟨?_,r⟩
      intro k hk
      cases k with
      | zero =>
        change ¬trigger w=true
        rw [e];decide
      | succ k => exact l k (by omega)

private theorem inspect_low {v w : Nat} (n : Nat) (h : v%2^(7+12*n)=w%2^(7+12*n)) :
    inspect v n=inspect w n := by
  induction n generalizing v w with
  | zero => exact h
  | succ n ih =>
    have t : trigger v=trigger w := by
      have g : v%128=w%128 := Triple.low 7 (by omega) h
      unfold trigger
      exact decide_eq_decide.mpr (by omega)
    rw [inspect,inspect,t]
    split
    · rfl
    apply ih
    apply advance_congr
    rwa [show 7+12*n+12=7+12*(n+1) by omega]

def result (a b x y e : Bool) := !e && select a b x y

set_option maxHeartbeats 3000000 in
private theorem computed (a b x y e : Bool) :
    inspect (load (stored a b x y e 0)) (duration a b e) =
      if result a b x y e then 83 else 102 := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases e <;> decide +kernel

theorem readout (a b x y e : Bool) (u : Nat) :
    let v := load (stored a b x y e u)
    let n := duration a b e
    live v n ∧ trigger (word v n)=result a b x y e ∧
      (result a b x y e=false → word v n%4=2) := by
  have low : load (stored a b x y e u)%2^386=load (stored a b x y e 0)%2^386 := by
    have h := stored_low a b x y e u
    unfold load
    omega
  have h := inspect_low (duration a b e)
    (Triple.low _ (by unfold duration;split <;> decide) low)
  rw [computed] at h
  have lt : inspect (load (stored a b x y e u)) (duration a b e)<128 := by
    rw [h];split <;> decide
  obtain ⟨p,g⟩ := valid lt
  rw [h] at g
  dsimp only
  refine ⟨p,?_⟩
  clear h lt low
  cases t : result a b x y e <;> simp [t] at g
  · exact ⟨decide_eq_false (by omega),fun _ => by omega⟩
  · exact ⟨decide_eq_true (by omega),by simp⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Route
