import Rule30.CanalClimbRelayTable
import Rule30.ForwardLoomBraidRelaySeries
import Rule30.Locality

namespace Rule30.CanalClimb.Relay
open ForwardLoom.Braid ForwardLoom.Braid.Relay
open Rule30.Plan.Packed (pack pack_lt pack_bit join)
open Packet (Has evolve)

abbrev Program := ForwardLoom.Braid.Relay.Plan

theorem lastPair {x y : Row} {m : Mode} {b d : Bool}
    (l : Routing.Op.LeftEq x ((readGate m).load y)) (h : Holds x d b)
    (t : Fin 17) (a : Fin 2) :
    run x t (-15 + (t.val:Int) + a.val) = pairCell m b false 0 t a := by
  have cmd : Has x (-23) 23 (readGate m).bits := by
    have g := (Routing.Op.readied (safeRead m) l).1
    cases m <;> exact g
  let tail (i : Nat) := x (0+↑(15:Nat)+i)
  have more := Has.append h (show Has x (0+↑(15:Nat)) 4 (pack tail 4) by
    intro i u
    simp only [pack_bit,u,decide_true,Bool.true_and,tail])
  have all := cmd.append (by simpa using more : Has x (-23+↑(23:Nat)) (15+4)
      (join 1 15 (stored d b) (pack tail 4)))
  have r := (all.after t.val (m:=10) (by omega)) (8+a.val) (by omega)
  rw [show -15+(t.val:Int)+a.val = -23+(t.val:Int)+↑(8+a.val:Nat) by omega]
  exact r.symm.trans (guardTable m b d ⟨pack tail 4,pack_lt _ _⟩ t a)

theorem finalPair (p : Program) (k : Nat) (d b : Bool) (e : Row)
    (t : Fin 17) (a : Fin 2) :
    run (p.seed d b e) (29*k+t.val) (site k-15+t.val+a.val) =
      pairCell (p.mode k) (p.pin b k) false 0 t a := by
  obtain ⟨l,h⟩ := p.runAll d b e k
  have z := lastPair (m:=p.mode k)
    (y:=(rebuild (p.incoming k)).load (p.deck (k+1))) (l.trans (installed p k)) h t a
  rw [atTurn,view_run,view,←run_add] at z
  rw [show site k-15+t.val+a.val=site k+(-15+(t.val:Int)+a.val) by omega]
  exact z

end Rule30.CanalClimb.Relay
