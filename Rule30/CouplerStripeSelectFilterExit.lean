import Rule30.CouplerStripeSelectFilterFlight

/-! The last eleven ticks yield both literal program outputs and a low guard. Only a common effective input reaches the western clock before that tick. -/
namespace Rule30.WriteChain.Select.Filter
open Switch.Register (right Shared)
open Latch (Inlet Carry State Op)
open Return (Lower)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def trace (x : Row) (t : Nat) := fold (right x t 1) (right x t 2)

def leave (d : Nat) := 67+d

variable {x y : Row} {a b u v : Bool} {d : Nat}

theorem arrived (h : Inlet x (tray d) (entry d) a b) (l : d<4) :
    right x (leave d) 1=a ∧ right x (leave d) 2=false ∧ right x (leave d) 3=b := by
  obtain ⟨z,m⟩ := packet h
  obtain ⟨p,q,r⟩ := wires m 11 (by decide)
  obtain ⟨s,g,f⟩ := finished ⟨d,l⟩ a b z
  rw [show leave d=coast d+11 by unfold leave coast;omega,Switch.Register.add]
  exact ⟨p.trans s,q.trans g,r.trans f⟩

theorem covered (h : Inlet x (tray d) (entry d) a b) (l : d<4)
    (i : Nat) (c : i<3) :
    trace x (64+d+i)=obs (blank d) (8+i) := by
  obtain ⟨z,m⟩ := packet h
  have g := wires m (8+i) (by omega)
  rw [trace,show 64+d+i=coast d+(8+i) by unfold coast;omega,Switch.Register.add,
    g.1,g.2.1]
  exact common ⟨d,l⟩ a b z ⟨i,c⟩

theorem commonExit (h : Inlet x (tray d) (entry d) a b)
    (g : Inlet y (tray d) (entry d) u v) (l : d<4)
    (t : Nat) (c : t<leave d) : trace x t=trace y t := by
  by_cases e : t<64+d
  · have shared (j : Int) (a : 0≤j) (b : j≤2) :
        right x t j=right y t j := by
      have k : j+2*↑t<entry d := by unfold entry;omega
      exact (Code.cone h.lower _ _ a k).trans (Code.cone g.lower _ _ a k).symm
    rw [trace,trace,shared 1 (by decide) (by decide),shared 2 (by decide) (by decide)]
  obtain ⟨i,rfl⟩ : ∃i,t=64+d+i := ⟨t-(64+d),by omega⟩
  have m : i<3 := by unfold leave at c;omega
  rw [covered h l _ m,covered g l _ m]

end Rule30.WriteChain.Select.Filter
