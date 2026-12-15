import Rule30.CompassBellApertureSevenSelectRun

/-!
Ordinary evolution writes the equality of two distant literal inputs
at site 17. The next 53 ticks use that bit in the alarm decision.
The diagnostic change is confined to site 17 at the read time.
-/
namespace Rule30.Watched.Control.Seven.Edge

def delayRail (r : Rail) : Nat → Nat → Rail
  | _,0 => r
  | d,n+1 => shove (delayRail r (d+1) n) (clock d)

theorem shiftOne {d : Nat} {s : Row} (h : Live d s) (r : Rail) :
    step (paste (shove r (clock d)) s)=paste r (step s) := by
  funext i
  by_cases g : i≤0
  · let x := (s 1).toNat
    have b : x.testBit 0=s 1 := by unfold x;cases s 1 <;> rfl
    have a (j : Int) (l : j≤↑(1:Nat)) :
        paste (shove r (clock d)) s j=build (shove r (clock d)) x j := by
      rw [paste,build]
      split
      · rfl
      rw [show j=1 by omega]
      exact b.symm
    have k : clock d=false → x.testBit 0=false := fun e => by
      rw [b]
      exact Bool.eq_false_iff.mpr (fun u => h.quiet ((Watched.alarm_iff _).mpr
        ⟨(centerBit h).trans e,u⟩))
    change run (paste _ _) 1 i=_
    rw [cone a 1 i (by omega),run,run,Control.one _ _ _ k,build,paste,if_pos g,if_pos g]
  have e (j : Int) (l : 0≤j) : paste (shove r (clock d)) s j=s j := by
    rw [paste]
    split
    · rw [show j=0 by omega,centerBit h];rfl
    rfl
  rw [show paste r (step s) i=step s i from if_neg g,step,step,e _ (by omega),e _ (by omega),e _ (by omega)]

theorem prelude (r : Rail) {s : Row} {n d : Nat}
    (h : ∀ i : Int,i≤0 → s i=wall d i)
    (q : ∀ i<n, ¬alarm.fires (run s i)) :
    Gap (paste (delayRail r d n) s) n (paste r (run s n)) := by
  induction n generalizing s d with
  | zero => exact Gap.refl _
  | succ n ih =>
    have l : Live d s := ⟨h,q 0 (by omega)⟩
    have p : ∀ i<n, ¬alarm.fires (run (step s) i) := by
      intro i u
      change ¬alarm.fires (run (run s 1) i)
      rw [←run_add]
      exact q _ (by omega)
    have g := ih (restores l) p
    have j : Gap (paste (delayRail r d (n+1)) s) 1
        (paste (delayRail r (d+1) n) (step s)) := by
      rw [delayRail]
      refine ⟨shiftOne l _,?_⟩
      intro i u
      rw [show i=0 by omega,run,Watched.alarm_iff,paste,paste,if_pos (by decide),
        if_neg (by decide)]
      have a := l.quiet
      rw [Watched.alarm_iff,centerBit l] at a
      exact a
    have u := j.trans g
    rw [Nat.add_comm 1 n] at u
    rw [show run s (n+1)=run (step s) n by rw [Nat.add_comm,run_add];rfl]
    exact u

def circuit (n : Nat) (a b inv : Bool) :=
  paste (delayRail (selector inv) 0 (readTime n)) (launched n a b)

theorem written (n : Nat) (a b inv : Bool) :
    let y := run (circuit n a b inv) (readTime n)
    y 17=decide (a=b) ∧
    (∀ e : Bool, Result (copy e y) (outcome a b e inv) 53) := by
  have g := prelude (selector inv) (d:=0) (standard n a b) (assembled n a b).1
  dsimp only [circuit]
  rw [g.eq]
  refine ⟨generated _ _ _,?_⟩
  intro e
  have r (s : Row) : copy e (paste (selector inv) s)=paste (selector inv) (copy e s) := by
    funext i
    by_cases l : i≤0
    · cases e <;> simp [copy,paste,flip,l,show i≠17 by omega]
    cases e <;> simp [copy,paste,flip,l]
  rw [r]
  exact selected (assembled n a b).2 e inv

theorem decision (n : Nat) (a b inv : Bool) :
    Result (circuit n a b inv) ((a ^^ b) ^^ inv) (readTime n+53) := by
  have g := prelude (selector inv) (d:=0) (standard n a b) (assembled n a b).1
  have w := selected (assembled n a b).2 false inv
  simp only [copy,if_false,Bool.false_eq_true,outcome,Bool.xor_false,Result] at w
  rw [Result]
  split
  · rename_i e
    rw [if_pos e] at w
    exact g.completes w
  rename_i e
  rw [if_neg e] at w
  exact fun h => w (g.eventual.mp h)

end Rule30.Watched.Control.Seven.Edge
