import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightWest

/-!
Kernel check of all eight exposed eastern inputs, leaving a six-input gate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def joinWord (v : Nat) := join 1 16 13318 v

theorem front : ∀i : Fin 16, (13318 : Nat).testBit i.val=west (15-i.val) := by
  decide +kernel

theorem edge : ∀v : Fin 256,
    let y := evolve (joinWord v.val) 8
    y.testBit 7=gate v.val ∧ ∀i : Fin 7,y.testBit (6-i.val)=west i.val := by
  decide +kernel

variable {x : Row} {o : Int}

theorem joined (h : Wall x o) (i : Nat) (l : i<24) :
    (joinWord (word x o 8)).testBit i=x (o-16+↑i) := by
  by_cases v : i<16
  · have a := join_left (j:=0) (L:=1) (x:=13318) (y:=word x o 8) (by decide) v
    simp only [bit,Nat.one_mul,Nat.add_zero] at a
    rw [joinWord,a,show o-16+↑i=o-1-↑(15-i : Nat) by omega,h]
    exact front ⟨i,v⟩
  have a := join_right (j:=0) (L:=1) (x:=13318) (y:=word x o 8)
    (show 16≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at a
  rw [joinWord,a,takeWord _ _ _ _ (by omega),show o+↑(i-16 : Nat)=o-16+↑i by omega]

theorem near (h : Wall x o) :
    Rule30.run x 8 (o-1)=gate (word x o 6) ∧
    ∀j : Nat,j<7 → Rule30.run x 8 (o-1-1-↑j)=west j := by
  have e : word x o 8<256 := pack_lt _ _
  have g := edge ⟨_,e⟩
  have y := clock _ _ _ _ (joined h) 8 7 (by decide)
  rw [show o-16+↑(7:Nat)+↑(8:Nat)=o-1 by omega] at y
  refine ⟨y.symm.trans (g.1.trans ?_),?_⟩
  · rw [gate,gate,short,Nat.mod_eq_of_lt (show word x o 6<64 from pack_lt _ _)]
  intro j l
  have a := clock _ _ _ _ (joined h) 8 (6-j) (by omega)
  rw [show o-16+↑(6-j : Nat)+↑(8:Nat)=o-1-1-↑j by omega] at a
  exact a.symm.trans (g.2 ⟨j,l⟩)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
