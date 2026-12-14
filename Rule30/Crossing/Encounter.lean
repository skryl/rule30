import Rule30.Crossing.Chain

/-!
The linker runs between actual encounters. The selector is read
from a single cell. It determines how many source writes occur
and when the detector changes at each stage of the chain.
-/
namespace Rule30.PhaseReader.Memory.Route.Connect
open MovingCounter Packet Plan.Packed

variable {x : Row} {s : Bool} {n : Nat}

private theorem same (h : Ready x (n+1) s) (i : Int)
    (lo : -78 ≤ i) (hi : i ≤ 24*↑s.toNat+4) :
    x i = input 1 true false s i := by
  have table : ∀ b : Bool, ∀ j : Fin 107, j.val < 78+size b →
      (join 1 78 scan.bits (word b false)).testBit j.val =
      input 1 true false b (-78+j.val) := by decide +kernel
  have together : Has x (-78) (78+size s) (join 1 78 scan.bits (word s false)) := by
    apply Has.append (a:=scan.bits)
    · exact h.head.1
    · rw [show -(78:Int)+↑(78:Nat)=0 by decide];exact h.2
  have less : (i+78).toNat < 78+size s := by cases s <;> simp [size] at * <;> omega
  have upper : (i+78).toNat < 107 := by cases s <;> simp at * <;> omega
  have e := (together _ less).symm.trans (table s ⟨_,upper⟩ less)
  change x (-78+↑(i+78).toNat) = input 1 true false s (-78+↑(i+78).toNat) at e
  rwa [show -78+↑(i+78).toNat=i by omega] at e

theorem Ready.crossing (h : Ready x (n+1) s) : Crossing x 1 true false s true := by
  have z := (ready 1 true false s).cross
  have a : address (4*1) = -72 := by decide
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [same h _ (by omega) (by omega)]
    exact z.lane.mode
  · intro i lo hi
    rw [same h _ (by omega) (by omega)]
    exact z.lane.tape _ lo hi
  · constructor <;> rw [same h _ (by omega) (by omega)]
    · exact z.lane.receiver.low
    · exact z.lane.receiver.at1
    · exact z.lane.receiver.at2
    · exact z.lane.receiver.at3
    · exact z.lane.receiver.high
  · constructor <;> rw [atSite,same h _ (by omega) (by omega)]
    · exact z.gate.mode
    · exact z.gate.at5
    · exact z.gate.at4
    · exact z.gate.at3
    · exact z.gate.at2
    · exact z.gate.at1

theorem Ready.trigger (h : Ready x (n+1) s) : Trigger x 1 s.toNat true false true := by
  have z := active (ready 1 true false s)
  refine ⟨h.crossing.gate,h.crossing.lane.mode,?_,?_⟩
  · intro i lo hi
    rw [same h _ (by change -72 < i at lo;omega) (by omega)]
    exact z.tape _ lo hi
  · constructor <;> rw [atSite,same h _ (by omega) (by omega)]
    · exact z.marker.low
    · exact z.marker.at1
    · exact z.marker.at2
    · exact z.marker.at3
    · exact z.marker.high

theorem Ready.writes (h : Ready x (n+1) s) (u : Nat) (hu : u ≤ 2+s.toNat) :
    front x (16*u+4) (-78) = mode true false (u+1) := by
  by_cases e : u ≤ 2
  · have p := (compute_series h.crossing u e).low
    rw [atSite,Int.add_zero] at p
    exact p
  cases s with
  | false => simp at hu;omega
  | true =>
    simp at hu
    have d : u=3 := by omega
    subst u
    have p := (compute_series (selected h.trigger (by decide)) 2 (by decide)).low
    rw [atSite,Int.add_zero,← combine] at p
    exact p

theorem Ready.detect (h : Ready x (n+1) s) :
    (∀ u : Nat, 16*u < 48+delay s → front x (16*u) (-72) = false) ∧
    front x (48+delay s) (-72) = true ∧ front x (48+delay s) (-78) = s := by
  have p := encounter h.trigger (by decide)
  have a := p.1.mode
  have b := p.2.1.low
  rw [atSite,show address (4*1)+(-6) = -78 by decide] at a
  rw [atSite,show address (4*1)+0 = -72 by decide] at b
  rw [show arrival 1 s.toNat = 48+delay s by unfold arrival delay; omega] at a b
  refine ⟨?_,b,a.trans (by cases s <;> rfl)⟩
  intro u hu
  exact pending_signal h.trigger (by decide) u (by unfold delay at hu; omega)

def base (k : Nat) := 11+78*k
def ray (k : Nat) : Int := -78-118*k
def meeting (k : Nat) (s : Bool) := base k + (48+delay s)

private theorem reading (x : Row) (k t : Nat) (i : Int) :
    front (view x k) t i = front x (base k+t) (-118*k+i) := by
  rw [view,local_eq,atSite,← combine];rfl

/-- Every source write, the first detector change and the selected
output. In front coordinates, ray j is site j+t at tick t. -/
theorem Ready.effects {k : Nat} (h : Ready (view x k) (n+1) s) :
    let t := meeting k s
    let j := ray k
    front x (base k) (j+78) = s ∧
    (∀ a : Nat, a ≤ 2+s.toNat →
      front x (base k+(16*a+4)) j = mode true false (a+1)) ∧
    (∀ a : Nat, 16*a < 48+delay s → front x (base k+16*a) (j+6) = false) ∧
    front x t (j+6) = true ∧ front x t j = s ∧ front x (t+4) j = s := by
  intro t j
  obtain ⟨wait,yes,at_read⟩ := h.detect
  have t₁ : -118*(k:Int)+(-78) = j := by unfold j ray;omega
  have t₂ : -118*(k:Int)+(-72) = j+6 := by unfold j ray;omega
  rw [reading,t₁] at at_read
  rw [reading,t₂] at yes
  refine ⟨?_,?_,?_,yes,at_read,?_⟩
  · have p := h.crossing.lane.receiver.low
    rw [view,atSite,show -118*(k:Int)+0=j+78 by omega] at p
    exact p
  · intro a ha
    have p := h.writes a ha
    rw [reading,t₁] at p;exact p
  · intro a ha
    have p := wait a ha
    rw [reading,t₂] at p;exact p
  · have e : t+4=tick k s := by unfold t meeting base tick;omega
    rw [e]
    have p := h.output
    rwa [selected_site,atSite,Int.add_zero] at p

theorem physical (n : Nat) (u v : Bool) (k : Nat) (hk : k ≤ n) :
    let x := initial n u v
    let s := Branch.selector u v
    let t := meeting k s
    let j := ray k
    front x (base k) (j+78) = s ∧
    (∀ a : Nat, a ≤ 2+s.toNat →
      front x (base k+(16*a+4)) j = mode true false (a+1)) ∧
    (∀ a : Nat, 16*a < 48+delay s → front x (base k+16*a) (j+6) = false) ∧
    front x t (j+6) = true ∧ front x t j = s ∧ front x (t+4) j = s :=
  (sequence n u v k hk).effects

end Rule30.PhaseReader.Memory.Route.Connect
