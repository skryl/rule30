import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkTriplePrepare

/-!
The computed product itself becomes the next contact. Any finite
command list, followed by the ordinary WestEight gate forever,
uses this growing register on the same orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

variable (d : Nat) (u v e : Bool) (w : Nat) (cs : List Op)

def input := word (board d u v e w) (cut d) (9*distance d+29+w)
def stored := evolve (input d u v e w) (date d)

theorem feed (i : Nat) :
    (input d u v e w).testBit i=initial d u v e w cs (cut d+↑i) := by
  rw [original _ _ _ _ _ _ _ (by omega),input]
  by_cases a : i<9*distance d+29+w
  · exact takeWord _ _ _ _ a
  rw [word,pack_bit,decide_eq_false a,Bool.false_and,board,if_neg (by unfold cut;omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt
    (show w≤(cut d+↑i).toNat by unfold cut;omega) Nat.lt_two_pow_self)).symm

theorem register : East (Rule30.run (initial d u v e w cs) (date d)) (site d)
    (stored d u v e w) := by
  intro i
  have h := clock _ _ _ (i+2*date d+1) (fun j _ => feed d u v e w cs j) (date d) i (by omega)
  rw [show cut d+↑i+↑(date d)=site d+↑i by rw [←diagonal];omega] at h
  exact h.symm

theorem product : (stored d u v e w).testBit 0=(u && v && e) := by
  have h := register d u v e w [] 0
  rw [show site d+↑(0:Nat)=site d by omega] at h
  exact h.symm.trans (live d u v e w []).2.2.2

theorem commands (ds : List Op) :
    let x := initial d u v e w (cs++ds)
    let y := Rule30.run x (date d+8*cs.length)
    Ready y (site d-↑cs.length) ds ∧
    East y (site d-↑cs.length) (compute cs (stored d u v e w)) := by
  dsimp only
  rw [Rule30.run_add]
  exact prefixRun cs (installed _ _ _ _ _ _) (register _ _ _ _ _ _)

theorem forever (k : Nat) :
    Holds (Rule30.run (initial d u v e w cs) (date d+8*cs.length+8*k))
      (site d-↑cs.length-↑k) (history (compute cs (stored d u v e w)) k) := by
  have h := commands d u v e w cs []
  dsimp only at h
  rw [List.append_nil] at h
  rw [Rule30.run_add]
  exact orbit ⟨h.1,h.2⟩ k

theorem nextGate (c : Op) :
    Rule30.run (initial d u v e w (c::cs)) (date d+8) (site d-1)=
      call c (stored d u v e w%256) := by
  rw [Rule30.run_add,Command.pulse (installed d u v e w (c::cs)),strip (register _ _ _ _ _ _)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
