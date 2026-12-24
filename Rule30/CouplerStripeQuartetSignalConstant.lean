import Rule30.CouplerStripeQuartetSignalPath

/-! The rank is monotone under every transition preserving a
fixed XOR. It must return after a full period. Equal rank half
a period apart then forces equality of the entire pair of states. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {d : Data} {f g : Nat → Frame} {P v : Nat}

theorem Data.Constrains.bound {i j : Nat}
    (m : d.Constrains i j) (b : d.track i j=0 ∨ d.track i j=3) (p q : Bool) :
    d.forward i j (d.hop i p) (d.hop j q) := by
  obtain ⟨_,w,x,y,z⟩ := m b
  cases p <;> cases q
  · exact w
  · exact x
  · exact y
  exact z

def level (d : Data) (f g : Nat → Frame) (t : Nat) :=
  d.height (d.label (f t)) (d.label (g t))

theorem Related.rises (c : Related f g v) (r : v=0 ∨ v=3)
    (h : Path f P) (a : Path g P) (l : 0<P) (e : d.Known) (z : Ranked d) (t : Nat) :
    level d f g t≤level d f g (t+1) := by
  obtain ⟨p,x⟩ := (h.records l e t).2.2.2
  obtain ⟨q,y⟩ := (a.records l e t).2.2.2
  have w := (z _ _ (h.active l e t) (a.active l e t)).bound
    (by rw [c.record h a l e];exact r) p q
  rw [x,y] at w
  exact w ((c.record h a l e t).trans (c.record h a l e (t+1)).symm)

theorem Related.half (c : Related f g v) (r : v=0 ∨ v=3)
    (h : Path f P) (a : Path g P) (l : 0<P) (e : d.Known) (z : Ranked d) (t : Nat) :
    level d f g t=level d f g (t+P) := by
  have many (s n : Nat) : level d f g s≤level d f g (s+n) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [←Nat.add_assoc]
      exact Nat.le_trans ih (c.rises r h a l e z _)
  have b := many (t+P) P
  unfold level at b
  rw [h.cycle,a.cycle] at b
  exact Nat.le_antisymm (many t P) b

theorem Related.agree (c : Related f g v) (r : v=0 ∨ v=3)
    (h : Path f P) (a : Path g P) (l : 0<P) (e : d.Known) (z : Ranked d) (t : Nat) :
    d.label (f t)=d.label (g t) := by
  have p := z _ _ (h.active l e t) (a.active l e t)
    (by rw [c.record h a l e];exact r)
  obtain ⟨_,_,u,_⟩ := h.records l e t
  obtain ⟨_,_,w,_⟩ := a.records l e t
  rcases p.1 with m|m
  · exact m
  apply False.elim
  apply m
  rw [u,w,←h.mirror,←a.mirror]
  exact c.half r h a l e z t

end Rule30.WriteChain.Quartet.Signal
