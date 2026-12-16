import Rule30.QueueVetoFuseTrackVelocityResult

/-! A spatially periodic eastern tail bounds the frontier of any
nontrivial Flare half. The tail need not return to its initial
configuration and no queue hypothesis is used. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass.Queue.Flare
open Splice (pack left right)
set_option maxRecDepth 8192
set_option Elab.async false
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def Eastern (x : Row) (d : Int) (P : Nat) :=
  0<P ∧ ∀ i≥d,x (i+↑P)=x i

def Bound (x : Row) (m : Int) :=
  ∀ t : Nat,∀ b p : Int,History.Edge (run x t) b p → b≤m+↑t

def delay (m a : Int) := (3*(m-a)+3455).toNat/23

variable {x : Row} {a b d m q p : Int} {P t : Nat}

theorem Eastern.walk (h : Eastern x d P) (t : Nat) :
    Eastern (run x t) (d+↑t) P := by
  refine ⟨h.1,?_⟩
  induction t with
  | zero => rw [run,Int.natCast_zero,Int.add_zero];exact h.2
  | succ t ih =>
    intro i l
    rw [run,step,step,show i+↑P-1=i-1+↑P by omega,show i+↑P+1=i+1+↑P by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Eastern.cap (h : Eastern x d P) (e : History.Edge x b p) :
    b≤d+↑P+142 := by
  apply Int.le_of_not_gt
  intro l
  have n := h.1
  let i := d+(b-↑P-d)%143
  have a : d≤i := by unfold i;omega
  have u : i+↑P<b := by unfold i;omega
  have w := h.2 i a
  rw [e.1 _ u,e.1 _ (by omega)] at w
  apply e.2
  have f := h.2 (b-↑P) (by omega)
  rw [Int.sub_add_cancel,e.1 (b-↑P) (by omega)] at f
  rw [f]
  exact (same (by unfold i;omega)).trans (w.symm.trans (same (by unfold i;omega)))

theorem Eastern.bound (h : Eastern x d P) : Bound x (d+↑P+142) := by
  intro t b p e
  have l := (h.walk t).cap e
  omega

theorem clockBound (c : Clock) : Bound c.x (limit c) :=
  fun _ _ _ h => cap c h.1

theorem Bound.stable (g : Bound x m) (h : History.Spot x q a) (l : delay m a<t)
    (i : Nat) (e : i<size) (v : Fits (run x t) b (node i)) : 4096≤(node i).cost := by
  have z := g _ _ _ (v.edge (closed e).1)
  unfold delay at l
  apply Nat.le_of_not_gt
  intro u
  have w := fast h e v (by omega)
  omega

theorem Bound.future (g : Bound x m) (h : History.Spot x q a) (l : delay m a<t)
    (ht : History.Spot (run x t) (q+39*↑t) b) (u : Nat) :
    ∃ r,History.Spot (run x (t+u)) (q+39*↑(t+u:Nat)) r ∧ r≤b+164 := by
  obtain ⟨r,f,_⟩ := ht.walk u
  obtain ⟨i,v,k⟩ := obtainFit f
  rw [run_add,show q+39*↑(t+u:Nat)=q+39*↑t+39*↑u by omega]
  exact ⟨r,f,slow ht v k (g.stable h l)⟩

theorem Bound.ceiling (g : Bound x m) (h : History.Spot x q a)
    (f : Base (run x t) b p) : b≤m+↑(delay m a)+165 := by
  obtain ⟨r,k,e⟩ : ∃ r,History.Spot (run x t) (q+39*↑t) r ∧ r≤m+↑(delay m a)+165 := by
    by_cases u : t≤delay m a
    · obtain ⟨r,k,_⟩ := h.walk t
      have z := g _ _ _ k
      exact ⟨r,k,by omega⟩
    obtain ⟨r,k,_⟩ := h.walk (delay m a+1)
    have z := g _ _ _ k
    obtain ⟨d,y,w⟩ := g.future h (by omega) k (t-(delay m a+1))
    rw [Nat.add_sub_of_le (by omega : delay m a+1≤t)] at y
    exact ⟨d,y,by omega⟩
  have z := Phase.agree k.1 f
  apply Int.le_of_not_gt
  intro u
  exact k.2 ((f r (by omega)).trans (same (by omega)))

end Rule30.QueueVeto.FuseTrack.Velocity
