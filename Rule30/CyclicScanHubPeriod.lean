import Rule30.CyclicScanHubEndless

/-! An eventually periodic Relay controller has an eventually periodic
western tail even before the scan. Its period and pattern are common to
all record contents of the given size. -/
namespace Rule30.CyclicScan.Hub
open ForwardLoom.Braid
open ForwardLoom.Braid.Relay (Mode live Holds rebuild readGate)
open Routing.Op (LeftEq)
set_option Elab.async false

namespace Endless

open Diagonal.Packets
open Diagonal.Packets.Spatial (determines Repeats)

def boundary (j : Int) (m n q : Nat) := j-18-↑(setup m)-1-45*↑(n+q)

variable {p : Relay.Plan} {n q : Nat} (w : Input) (j : Int) (b : Bool)

theorem returnRow (h : Relay.Periodic p n q) (i : Int) (l : i≤boundary j w.length n q) :
    Ground.right (board w j p b) (setup w.length+29*(n+q)) i=
    Ground.right (board w j p b) (setup w.length+29*n) (i+↑(45*q:Nat)) := by
  let z := view (run (board w j p b) (setup w.length)) (j-18)
  have u : z=p.seed (Gate.survives w) b z := actual _ _ _ _
  have k := h.returned (Gate.survives w) b z (i+↑(setup w.length)-(j-18)) (by
    unfold boundary at l;omega)
  rw [←u] at k
  unfold z at k
  simp only [Ground.right,view_run,view,←run_add] at k
  rw [Ground.right,Ground.right]
  exact (congrArg (run (board w j p b) (setup w.length+29*(n+q))) (by omega)).trans
    (k.trans (congrArg _ (by omega)))

theorem common {v : Input} (g : v.length=w.length) (i : Int)
    (l : i<j+Gate.lip w.length) : board w j p b i=board v j p b i := by
  rw [board,board,CyclicScan.Canal.load,CyclicScan.Canal.load,g,if_pos l,if_pos l]

theorem west (h : Relay.Periodic p n q) :
    ∃ a r : Nat, 0<r ∧ a+r≤2^(2*(setup w.length+29*(n+q))) ∧
      ∀v : Input, v.length=w.length → ∀i≤boundary j w.length n q-↑a,
        board v j p b (i-r)=board w j p b i := by
  have := h.1
  obtain ⟨a,r,k,u,g⟩ := (determines (d:=45*q) (by omega)
    (t:=setup w.length+29*(n+q)) (s:=setup w.length+29*n) (by omega)
      (returnRow w j b h)).repeats
  refine ⟨a,r,k,u,?_⟩
  intro v f i l
  rw [←common w j b f _ (by unfold boundary setup Gate.lip Gate.write Gate.stage at *;omega)]
  exact g _ l

end Endless

end Rule30.CyclicScan.Hub
