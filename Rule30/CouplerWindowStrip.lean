import Rule30.CouplerWindowMarker
import Rule30.CopperActual

/-! A stationary Canal receiver cannot sit in the interior of a
raw Queue clearance after it has been quiet for sixteen ticks.
This also rules out identifying its third or fourth input directly
with the uncollided low of the standard Copper flight. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Ancestry
open Rotor.Front.Pair.Compass
namespace Window

variable {x : Row} {b : Int} {p t : Nat}

theorem occupied (h : Primed x b p) :
    ∃ i, b+2≤i ∧ i≤b+5 ∧ x i=true := by
  have valid : ∀ k : Fin 13, ∀ a : Bool, depth k.val a false false false false<16 :=
    by decide +kernel
  apply Classical.byContradiction
  intro r
  have z (i : Int) (u : b+2≤i) (v : i≤b+5) : x i=false :=
    Bool.eq_false_iff.mpr fun a => r ⟨i,u,v,a⟩
  have e := h.2
  rw [bound,z (b+2) (by omega) (by omega),z (b+3) (by omega) (by omega),
    z (b+4) (by omega) (by omega),z (b+5) (by omega) (by omega)] at e
  have k := valid ⟨p%13,by omega⟩ (x (b+1))
  simp only [depth,Nat.mod_mod] at k e
  omega

theorem outside (a : Queue.Panel) (k : Nat)
    (h : a.clear k (Ruler.frame x t)=true) (w : Primed (run x t) b p) :
    b+2≤a.tap k+↑t ∨ a.source+↑t≤b+5 := by
  obtain ⟨i,u,v,r⟩ := occupied w
  apply Classical.byContradiction
  intro n
  have z := ((a.blank ..).mp h).2 (i-↑t) (by omega) (by omega)
  rw [Ruler.frame,Int.sub_add_cancel,r] at z
  contradiction

theorem placement (a : Queue.Panel) (j k i : Nat) (offset : Int)
    (h : a.clear k (Ruler.frame x t)=true) (r : 3≤a.distance j)
    (d : i+2<Copper.depth a j k) (o : offset=3 ∨ offset=4)
    (align : b+offset=a.tap j+↑t-↑i) (w : Primed (run x t) b p) : False := by
  have g := outside a k h w
  have v := (a.geometry j).2.1
  have z := (a.geometry k).2.1
  unfold Copper.depth at d
  omega

/-- On the actual marked-source interface the low is present, but
necessarily misses both direct input locations of a waiting station. -/
theorem misses (a : Queue.Panel) (s j : Nat) (u : Pulse.Word) (m : Nat)
    (h : Copper.Signal a x s j u m) (i : Nat) (g : 2*i<m+8) :
    let t := s+a.P*Copper.standby j u m
    let r := a.tap (Queue.limit j u+2)-↑i+↑t
    run x (t+i) r=false ∧
      (Lower x b p → Quiet x b t → (16≤t ∨ 16≤bound x b p) → b+3≠r ∧ b+4≠r) := by
  dsimp only
  refine ⟨h.2.2.2 i g,?_⟩
  intro l q e
  have w : Primed (run x (s+a.P*Copper.standby j u m)) b (p+(s+a.P*Copper.standby j u m)) := by
    rcases e with r|r
    · exact prime l q r
    exact (show Primed x b p from ⟨l,r⟩).wait q
  let k := Queue.limit j u+2
  have r : 3≤a.distance k := by
    have z := Copper.spacing a 0 k
    rw [Nat.zero_add] at z
    have v := (a.geometry 0).1
    unfold k at *
    omega
  have d : i+2<Copper.depth a k (Copper.ceiling j u m) := by
    have v : m+8≤Copper.depth a k (Copper.ceiling j u m) := Copper.width a j u m []
    omega
  constructor
  · intro a3
    exact placement a k _ i 3 h.1.1 r d (.inl rfl) (by unfold k;omega) w
  intro a4
  exact placement a k _ i 4 h.1.1 r d (.inr rfl) (by unfold k;omega) w

end Window
end Rule30.Coupler
