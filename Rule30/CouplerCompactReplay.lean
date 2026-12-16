import Rule30.CouplerCompactCycle

/-! Replay the beginning of any repeated strip on a genuine
finite-patch row. The eastern choices are discarded entirely. -/
namespace Rule30.Coupler.Wicket.Compact
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


variable {a : Int} {k m n : Nat} {x y z : Row}
variable {r : Nat → Row}

theorem turn (h : Loop r a n m) (t : Nat) : Same a n
    (step (r (t%(11*m)))) (r ((t+1)%(11*m))) := by
  have d := Nat.mod_lt t (show 0<11*m by have := h.positive;omega)
  have g := h.rule _ d
  rw [←Nat.mod_add_mod]
  by_cases e : t%(11*m)+1=11*m
  · rw [e,Nat.mod_self]
    rw [e] at g
    exact fun i l => (g i l).trans (h.closes i l)
  rw [Nat.mod_eq_of_lt (by omega : t%(11*m)+1<11*m)]
  exact g

theorem cone (h : Loop r a n m) (e : Same a n x (r 0)) (t : Nat)
    (i : Int) (g : i+↑t<a+↑n) : run x t i=r (t%(11*m)) i := by
  induction t generalizing i with
  | zero => rw [run,Nat.zero_mod];exact e i (by omega)
  | succ t ih =>
    rw [←turn h t i (by omega),run,step,step,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem replay (h : Loop r a n m) (e : Same a n x (r 0)) (b : width k≤n) :
    Survives x a k := by
  refine ⟨transfer (fun i l => (e i l).symm) (by unfold width at b;omega) h.start,?_⟩
  intro j l v
  rw [Low,cone h e _ _ (by unfold width at b;omega),Nat.mul_mod_mul_left,
    h.high _ (Nat.mod_lt _ h.positive)] at v
  contradiction

theorem realize (h : Cycle a n) (b : width k≤n) :
    ∃x,Survives x a k ∧ ∀i,a+↑(width k)≤i → x i=false := by
  obtain ⟨m,_,r,s⟩ := h
  exact patched (replay s (x:=r 0) (fun _ _ => rfl) b)

theorem equivalence (a : Int) : Forever a ↔ ∀n,Cycle a n := by
  rw [←compact]
  constructor
  · intro h n
    obtain ⟨x,s⟩ := h (2^n)
    exact extract s
  intro h k
  obtain ⟨x,p,_⟩ := realize (h (width k)) (Nat.le_refl _)
  exact ⟨x,p⟩

theorem cofinal (a : Int) : Forever a ↔ ∀w,∃n,w≤n ∧ Cycle a n := by
  constructor
  · exact fun h w => ⟨w,Nat.le_refl _,(equivalence a).mp h w⟩
  intro h
  apply (compact a).mp
  intro k
  obtain ⟨n,l,y⟩ := h (width k)
  obtain ⟨x,p,_⟩ := realize y l
  exact ⟨x,p⟩

end Rule30.Coupler.Wicket.Compact
