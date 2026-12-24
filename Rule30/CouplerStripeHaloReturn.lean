import Rule30.CouplerStripeHaloFeedback

/-! The two branches of the spacing test occur arbitrarily late on one
orbit. A finite prefix is used only as an exact light-cone argument.
The physical row has the same alternating exterior on both sides. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {r : Nat}

/-- Finite-horizon version of the bound on intervals with no retry. -/
private theorem bounded {w : Word} (h : normal w) (n : Nat)
    (a : ∀t≤n+3,¬Retry (evolve w t)) : score (evolve w n)≤score w+2 := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases n with
    | zero => rw [evolve];omega
    | succ n =>
      cases n with
      | zero =>
        have p := scored w
        have q := scored (tick w)
        have l := accounting w
        change score (tick w)≤_
        omega
      | succ n =>
        rcases controlled h (a 0 (by omega)) (a 3 (by omega)) with c|c
        · have b := ih (n+1) (by omega) (h.always 1)
            (fun t l => by rw [←add];exact a _ (by omega))
          rw [←add,show 1+(n+1)=n+1+1 by omega] at b
          exact Nat.le_trans b (Nat.add_le_add_right c _)
        have b := ih n (by omega) (h.always 2)
          (fun t l => by rw [←add];exact a _ (by omega))
        rw [←add,show 2+n=n+1+1 by omega] at b
        exact Nat.le_trans b (Nat.add_le_add_right c _)

private theorem find {w : Word} {s n : Nat} (h : normal w)
    (l : 2*place w (s+n)+s+3<s+n) :
    ∃t,s≤t ∧ t≤s+n+12 ∧ Pair (evolve w t) true false := by
  have a : ∃t,t≤n+3 ∧ Retry (evolve (evolve w s) t) := by
    apply Classical.byContradiction
    intro y
    have z := bounded (h.always s) n (fun t g p => y ⟨t,g,p⟩)
    rw [←add] at z
    have p := (scored (evolve w s)).2
    have q := (scored (evolve w (s+n))).1
    have u := Strip.width w (s+n)
    have v := Strip.width w s
    omega
  obtain ⟨t,g,p⟩ := a
  obtain ⟨i,j,b⟩ := p.soon
  refine ⟨s+t+i,by omega,by omega,?_⟩
  rw [add,add]
  exact b

theorem Start.recurs (h : Start x r) (k : Nat) :
    ∃t i n : Nat, k≤t ∧ k≤i ∧ 2*i+k<t ∧ k≤n ∧
      r+t=2*i+2+n ∧ Mark (run x t) i true false := by
  obtain ⟨a,g⟩ := h.deep (k+3)
  let s := a+9*k
  obtain ⟨m,u⟩ := h.deep (s+3)
  let cap := r+2*(s+m+12)+4
  obtain ⟨w,b,e⟩ := h.approx cap
  have far (t j : Nat) (l : t≤s+m+12) (f : ¬Short x j t) :
      2*place w t+j<t := by
    apply Classical.byContradiction
    intro q
    apply f
    intro i v
    exact ((e.after t) i (by dsimp [cap];omega)).trans
      ((running w t).1 _ (by omega))
  obtain ⟨t,l,d,p⟩ := find (s:=s) (n:=m) b (far _ _ (by omega) (u _ (by omega)))
  have q := far t (k+3) d (g t (by dsimp [s] at l;omega))
  have z := Nat.le_trans (traverses b k) (place_mono w
    (show 9*k≤t by dsimp [s] at l;omega))
  exact ⟨t,place w t,r+t-(2*place w t+2),by omega,z,by omega,by omega,by omega,
    markOfPair (running w t) p (e.after t) (by dsimp [cap];omega)⟩

theorem Start.again (h : Start x r) (k : Nat) :
    ∃t i n : Nat, k≤t ∧ k≤i ∧ 2*i+k<t ∧ k≤n ∧
      Mark (run x t) i true false ∧ Mark (run x (t+2)) i false false ∧
      Span (run x t) n ∧ Span (run x (t+2)) (n+2) ∧ ¬Span (run x (t+4)) (n+4) := by
  obtain ⟨t,i,n,l,d,p,u,e,b⟩ := h.recurs k
  obtain ⟨f,a,g⟩ := b.feedback (h.1.future t) e
  have c := b.relay.2.2.2.2 rfl
  obtain ⟨_,v,w⟩ := c.feedback (n:=n+2) ((h.1.future t).future 2) (by omega)
  refine ⟨t,i,n,l,d,p,u,b,?_⟩
  rw [show t+4=t+2+2 by omega,run_add x (t+2),run_add x t 2]
  exact ⟨c,f,g.mpr a,fun j => Bool.false_ne_true (v.symm.trans (w.mp j))⟩

end Rule30.WriteChain.Halo
