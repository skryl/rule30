import Rule30.CouplerCopyDart

/-! Any two complete Dart contacts on a transmitting orbit have
the same spacetime coordinates. Their measured gap classes cannot
trade a thirteen-tick difference in gate latency. -/
namespace Rule30.Coupler.Copy
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed Copper

variable {x : Row} {d e : Int} {u t g k : Nat} {a b c f : Bool}

theorem incompatible {r : Bool} (h : Adjacent.Gate x d a b)
    (w : Nand.Gate (run x 13) d r c f) : False := by
  have q : ∀ i : Fin 13,(0x1a61:Nat).testBit i.val=ground 2 (12-i.val) := by decide +kernel
  have p : Has x (d-12) 13 0x1a61 := by
    intro i hi
    rw [show d-12+↑i=d-↑(12-i:Nat) by omega,h.1]
    exact q ⟨i,hi⟩
  have v := h.2
  rw [show d+1=d-12+↑(13:Nat) by omega] at v
  have z := (p.append v).after 13 (m:=3) (by decide) 2 (by decide)
  rw [show d-12+↑(13:Nat)=d+1 by omega] at z
  have y : ∀ m n r j l : Bool,
      (evolve (join 1 13 0x1a61 (Adjacent.key m n)) 13).testBit 2≠
      (Nand.key r j l).testBit 2 := by decide +kernel
  exact y a b r c f (z.trans (w.2 _ (by decide)).symm)

theorem equalLatency (h : Dart.Ready (run x u) d g a b) (p : 0<g)
    (v : Dart.Ready (run x t) d k c f) (l : 0<k)
    (q : u+Dart.latency g=t+Dart.latency k) : t=u := by
  unfold Dart.latency at q
  by_cases i : g=1
  · rw [if_pos i] at q
    by_cases j : k=1
    · rw [if_pos j] at q;omega
    rw [if_neg j] at q
    rw [show t=u+13 by omega,run_add] at v
    rw [i] at h
    exact False.elim (incompatible (Dart.adjacent h) (Dart.longer v l j))
  rw [if_neg i] at q
  by_cases j : k=1
  · rw [if_pos j] at q
    rw [show u=t+13 by omega,run_add] at h
    rw [j] at v
    exact False.elim (incompatible (Dart.adjacent v) (Dart.longer h p i))
  rw [if_neg j] at q
  omega

theorem uniqueGate (h : Dart.Ready (run x u) d g a b) (p : 0<g) (s : Duo.active a b)
    (v : Dart.Ready (run x t) e k c f) (l : 0<k) :
    Duo.active c f ∧ t=u ∧ e=d := by
  have w : Pulse (run x (u+Dart.latency g)) d :=
    (dart h p).mpr ⟨s,0,by simp,by simp⟩
  obtain ⟨o,m,q,z⟩ := (dart v l).mp w
  have y : Pulse (run x (t+Dart.latency k)) e :=
    (dart v l).mpr ⟨o,0,by simp,by simp⟩
  obtain ⟨_,n,r,_⟩ := (dart h p).mp y
  have e₀ : e=d := by omega
  rw [e₀] at v
  exact ⟨o,equalLatency h p v l (by omega),e₀⟩

end Rule30.Coupler.Copy
