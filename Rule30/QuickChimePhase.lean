import Rule30.QuickChimeMask

/-! Recover position from samples at fixed separations. Three probes
identify the phase modulo 101. Near the gap, the earlier probes
and the previous sample distinguish all 101 shifted copies. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
open Rule30.HiddenTile.Oak (wave)
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

variable {r : Nat → Row} {t a : Nat} {b : Bool}

private theorem middle :
    ∀v : Fin 101, tone v.val=false → tone (v.val+97)=false →
      tone (v.val+53)=true → tone (v.val+155)=true →
      tone (v.val+258)=false → tone (v.val+361)=true → False := by
  decide +kernel

theorem supports (g : sectionAt r a b) (u : Nat) (l : 53≤u) (h : u≤121714) :
    r (a+u) sensor=tone u := by
  rw [sensor,g _ h,tail _ _ l]

theorem early (g : sectionAt r a b) (f : hear r t) (l : a≤t) (h : t≤a+61000) :
    t=a+48 ∧ b=true := by
  obtain ⟨z,-,f₁,f₂,f₃,-⟩ := f
  dsimp only at z f₁ f₂ f₃
  let u := t-a
  have v : u%101=48 := by
    apply phase
    all_goals rw [←supports g _ (by unfold u;omega) (by unfold u;omega),←Nat.add_assoc,
      show a+u=t by unfold u;omega]
    · exact f₁
    · exact f₂
    · exact f₃

  by_cases y : u<53
  · have e : t=a+48 := by unfold u at *;omega
    refine ⟨e,?_⟩
    rw [Nat.add_zero,e,sensor,g 48 (by decide)] at z
    cases b
    · exact False.elim ((by decide : wave false 48≠false) z)
    rfl
  have ts : t+0=a+u := by unfold u;omega
  rw [ts,supports g u (by omega) (by unfold u;omega),tone,v] at z
  exact False.elim ((by decide : (0x15e9027ec0dfd15796a68c39e3:Nat).testBit 48≠false) z)

theorem before (g : sectionAt r a b) (f : hear r t) (l : t≤a) (h : a≤t+28000) :
    (t+101000-a)%101=48 := by
  obtain ⟨-,-,f₁,f₂,f₃,-⟩ := f
  dsimp only at f₁ f₂ f₃
  have step (j : Nat) (k : 60562≤j) (u : j≤60599) (z : r (t+j) sensor=false) :
      tone (t+101000-a+j)=false := by
    rw [show t+j=a+(t+j-a) by omega,supports g _ (by omega) (by omega),tone] at z
    rw [tone,show (t+101000-a+j)%101=(t+j-a)%101 by omega]
    exact z
  exact phase _ (step _ (by decide) (by decide) f₁)
    (step _ (by decide) (by decide) f₂) (step _ (by decide) (by decide) f₃)

theorem center {c : Bool} (g : sectionAt r a b) (q : sectionAt r (a+149221) c)
    (f : hear r t) (l : a+61000≤t) (h : t≤a+121714) : False := by
  let u := t-a
  obtain ⟨z,y,f₁,f₂,f₃,e⟩ := f
  dsimp only at z y f₁ f₂ f₃ e
  have prev : tone (u%101+97)=false := by
    rw [show t+149217=a+149221+(u-4) by unfold u;omega,
      supports q _ (by unfold u;omega) (by unfold u;omega),tone] at y
    rw [tone,show (u%101+97)%101=(u-4)%101 by unfold u;omega]
    exact y
  have now : tone (u%101)=false := by
    rw [show t+0=a+u by unfold u;omega,supports g _ (by unfold u;omega) (by unfold u;omega),tone] at z
    rw [tone,Nat.mod_mod];exact z

  have check (i : Nat) (hi : rowTap i≤361) (lo : u≤121353) :
      tone (u%101+rowTap i)=rowBit i := by
    have w := e i (by unfold rowTap at hi;omega)
    rw [show t+rowTap i=a+(u+rowTap i) by unfold u;omega,
      supports g _ (by unfold u;omega) (by omega),tone] at w
    rw [tone,show (u%101+rowTap i)%101=(u+rowTap i)%101 by omega]
    exact w
  by_cases m : u≤121353
  · exact middle ⟨u%101,by omega⟩ now prev
      (check 0 (by decide) m) (check 1 (by decide) m)
      (check 2 (by decide) m) (check 3 (by decide) m)
  have v := before q ⟨z,y,f₁,f₂,f₃,e⟩ (by omega) (by unfold u at m;omega)
  rw [show u%101=92 by unfold u;omega] at prev
  exact (by decide : tone (92+97)≠false) prev

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
