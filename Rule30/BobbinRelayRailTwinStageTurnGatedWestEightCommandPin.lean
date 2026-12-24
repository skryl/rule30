import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandLoad

/-!
A fresh command XOR acts on the computed bit and on no other eastern data.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {o : Int} {c : Op} {cs ds : List Op}

theorem cone (h : Ready x o (c::cs)) (i : Nat) (l : i<17) :
    (join 1 9 (token c) (word x o 8)).testBit i=x (o-9+↑i) := by
  by_cases a : i<9
  · have q := join_left (L:=1) (j:=0) (x:=token c) (y:=word x o 8) (by decide) a
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    exact q.trans (read h a).symm
  have q := join_right (L:=1) (j:=0) (x:=token c) (y:=word x o 8) (show 9≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at q
  rw [q,takeWord _ _ _ _ (by omega),show o+↑(i-9:Nat)=o-9+↑i by omega]

theorem pulse (h : Ready x o (c::cs)) :
    Rule30.run x 8 (o-1)=call c (word x o 8) := by
  have q := clock _ _ _ _ (cone h) 8 0 (by decide)
  rw [show o-9+↑(0:Nat)+↑(8:Nat)=o-1 by omega] at q
  exact q.symm.trans (chart c.m c.u ⟨word x o 8,pack_lt _ _⟩)

theorem startBit (m : Fin 5) (u : Bool) : (token ⟨m,u⟩).testBit 0=u := by
  have q : ∀m : Fin 5,∀u : Bool,(token ⟨m,u⟩).testBit 0=u := by decide +kernel
  exact q m u

/-- With the same incoming data and mode the two polarities
give opposite outputs. Every site farther east agrees, even if
the two remaining programs differ. -/
theorem exclusive {m : Fin 5}
    (h : Ready x o (⟨m,false⟩::cs)) (g : Ready y o (⟨m,true⟩::ds))
    (e : ∀i≥o,x i=y i) :
    Split (Rule30.run x 8) (Rule30.run y 8) (o-1) := by
  have z : Split x y (o-9) := by
    constructor
    · have a := read (i:=0) h (by decide)
      have b := read (i:=0) g (by decide)
      rw [startBit,show o-9+↑(0:Nat)=o-9 by omega] at a b
      rw [a,b]
      decide
    intro i l
    by_cases v : o≤i
    · exact e _ v
    let k := (o-1-i).toNat
    have a : k<8 := by unfold k;omega
    rw [show i=o-1-↑k by unfold k;omega,h _,g _,fitted _ k a,fitted _ k a]
    rfl
  rw [show o-1=o-9+↑(8:Nat) by omega]
  exact diverge z 8

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
