import Rule30.BeatWakeResult
import Rule30.HiddenTileSirenSync

namespace Rule30.Coupler.Beat.Wake
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j p q : Int} {n t : Nat}

/-! No assumption on the eastern half-row. The period-80 clock
has a unique predecessor on the full line because its 010 words
occur arbitrarily far east. A first discrepancy therefore persists. -/

theorem predecessor (h : step x=clock a (t+1)) : x=clock a t := by
  funext i
  have e : step x=step (clock a t) := h.trans (next a t).symm
  let j := i+88-((i-a+10*↑(t+1:Nat))%80)
  have l : i<j := by unfold j;omega
  have g (z : Row) (r : step z=clock a (t+1)) : z (j-1)=true := by
    apply HiddenTile.Siren.sync
    · rw [r,clock,same (p:=8) (by unfold j;omega)]
      rfl
    · rw [r,clock,same (p:=9) (by unfold j;omega)]
      rfl
    rw [r,clock,same (p:=10) (by unfold j;omega)]
    rfl
  have w := g x h
  have v := g _ (next a t)
  have down (n : Nat) : x (j-1-↑n)=clock a t (j-1-↑n) ∧
      x (j-2-↑n)=clock a t (j-2-↑n) := by
    induction n with
    | zero =>
      simp only [Int.natCast_zero,Int.sub_zero]
      refine ⟨w.trans v.symm,?_⟩
      rw [show j-2=j-1-1 by omega,HiddenTile.Siren.bit x,HiddenTile.Siren.bit (clock a t),e,w,v]
      rfl
    | succ n ih =>
      rw [show j-1-↑(n+1)=j-2-↑n by omega,show j-2-↑(n+1)=j-2-↑n-1 by omega]
      refine ⟨ih.2,?_⟩
      rw [HiddenTile.Siren.bit x,HiddenTile.Siren.bit (clock a t),e,ih.2,
        show j-2-↑n+1=j-1-↑n by omega,ih.1]
  have z := (down (j-1-i).toNat).1
  rwa [show j-1-↑(j-1-i).toNat=i by omega] at z

theorem persists (h : x≠clock a 0) (t : Nat) : run x t≠clock a t := by
  induction t with
  | zero => exact h
  | succ t ih => exact fun e=>ih (predecessor e)

theorem follow (h : Ready x a) (g : x≠clock a 0) :
    ∃d : Nat → Int,Path x (-a) d ∧ a+3≤d 0 := by
  have f (t : Nat) : ∃i,Spot (run x t) (-a+10*↑t) i := by
    have z : ∃j, run x t j≠clock a t j :=
      Classical.byContradiction (fun f=> persists g t
        (funext fun j=>Classical.byContradiction fun w=> f ⟨_,w⟩))
    obtain ⟨j,e⟩ := z
    have v : ∀i≤a+2-↑t,run x t i=bit (-a+10*↑t+i) := by
      intro i m
      rw [light_cone (x:=x) (y:=clock a 0) (t:=t) (i:=i)
        (fun j _ r=> (h j (by omega)).trans ((pure a) j (by omega)).symm),orbit,clock]
      exact same (by omega)
    rw [clock,show j-a+10*↑t= -a+10*↑t+j by omega] at e
    obtain ⟨i,z,d⟩ := first v e
    exact ⟨i,d⟩
  let d := fun t=>Classical.choose (f t)
  have r (t : Nat) : Spot (run x t) (-a+10*↑t) (d t) :=
    Classical.choose_spec (f t)
  refine ⟨d,fun t=>r t,?_⟩
  apply Classical.byContradiction
  intro e
  apply (r 0).2
  rw [run,h _ (by omega)]
  exact same (by omega)

end Rule30.Coupler.Beat.Wake
