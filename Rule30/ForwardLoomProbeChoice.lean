import Rule30.ForwardLoomProbeCode

/-! A complete criterion for a comparison at the stationary site.
Every possible west sees the same initial trace up to the start
of the double low. Our compiled west attains the first possible
separation tick. -/
namespace Rule30.ForwardLoom.Probe
open Watched.Control
open Motion.Vault.Ray (readout)
open Seam (LeftOf doubleLow)

def Visible (x y : Nat) := ∃t,readout x t≠readout y t

def Receives (x y : Nat) :=
  ∃p n,Fixed p n ∧ ¬doubleLow (build p x) ∧ doubleLow (build p y)

theorem first_change {x y : Nat} (v : Visible x y) : ∃r,Split x y r := by
  obtain ⟨t,e⟩ := v
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases a : ∃r<t,readout x r≠readout y r
    · obtain ⟨r,l,w⟩ := a
      exact ih _ l w
    refine ⟨t,?_,e⟩
    intro r l
    exact Classical.byContradiction fun d => a ⟨r,l,d⟩

theorem hidden {x y : Nat} (v : ¬Visible x y) (p : Rail) (t : Nat) :
    LeftOf (run (build p x) t) (run (build p y) t) t := by
  exact common_until (fun i _ => Classical.byContradiction fun e => v ⟨i,e⟩)
    p t (Nat.le_refl _)

theorem physical_iff (x y : Nat) : Receives x y ↔ Visible x y := by
  constructor
  · rintro ⟨p,n,_,q,s,z,r⟩
    apply Classical.byContradiction
    intro u
    exact q ⟨s,(hidden u p s 0 (by omega)).trans z,
      (hidden u p (s+1) 0 (by omega)).trans r⟩
  intro h
  obtain ⟨r,g⟩ := first_change h
  exact ⟨_,_,fixed x y r,g.signal.1,_,g.signal.2.1.1⟩

theorem optimal {x y r : Nat} (g : Split x y r) :
    let t := stop r (extra x y r)
    (∀p u,u≤t → run (build p x) u 0=run (build p y) u 0) ∧
      run (source x y r) (t+1) 0=true ∧ run (second x y r) (t+1) 0=false := by
  have h := g.signal
  exact ⟨g.minimum,h.2.2.2 _ (Nat.lt_succ_self _),h.2.1.1.2⟩

end Rule30.ForwardLoom.Probe
