import Rule30.CompassBellApertureSevenSoundPortRivetFreeRangeBound

/-! Equal samples at the same address must also start in the same
phase. The data east of the two clocks need not be the same. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Free.Range

variable {x y : Row} {s t a b p : Nat}

theorem phase (hx : Live x) (hy : Live y)
    (q : ∀u≤width b, view x (s+u) b=view y (t+u) b) : s%26=t%26 := by
  let u := (41-t%26)%26
  have k : (t+u)%26=15 := by unfold u;omega
  have atDist (d : Nat) (l : d≤6489) :
      run x (s+u) (-↑d)=run y (t+u) (-↑d) := by
    have z := congrArg Prod.fst (recover q (b+d) u (by unfold u width;omega))
    rwa [show (b:Int)-↑(b+d:Nat)= -↑d by omega] at z
  have v : (s+u)%26=15 := by
    apply (hx.edge _).mp
    have h : run x (s+u) (-4045)=run y (t+u) (-4045) := atDist 4045 (by decide)
    have g : run x (s+u) (-6489)=run y (t+u) (-6489) := atDist 6489 (by decide)
    rw [h,g,hy.edge]
    exact k
  omega

theorem identify (hx : Live x) (hy : Live y)
    (q : ∀u≤width (max a b), view x (s+u) a=view y (t+u) b) :
    a=b ∧ s%26=t%26 := by
  have e := unique hx hy q
  subst a
  rw [Nat.max_self] at q
  exact ⟨rfl,phase hx hy q⟩

theorem limits (h : Live x) (q : Repeats x b s p) (g : 0<p) :
    p%26=0 ∧ b<2^(2*p) := by
  have := phase (b:=b) (s:=s) (t:=s+p) h h (fun u _ => q u)
  exact ⟨by omega,bound h q g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Free.Range
