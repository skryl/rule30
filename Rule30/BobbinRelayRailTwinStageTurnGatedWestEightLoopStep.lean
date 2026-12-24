import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLoopTurn

/-! Only the chosen operation and the eastern data enter the light cone
of the next eastern word. This also identifies its first bit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {n : Nat} {a : Control n} {q : Fin n} {x : Row} {o : Int} {w : Nat}

theorem lands (a : Control n) (q : Fin n) (w : Nat) :
    East (launch a q (seed w)) 0 w := by
  intro i
  rw [launch,if_neg (by omega),Int.zero_add]
  exact (WestEight.launch w).1 i

theorem cone (h : At a q x o) (i : Nat) (l : i<17) :
    (join 1 9 (token (a.op q)) (word x o 8)).testBit i=x (o-9+↑i) := by
  by_cases below : i<9
  · have e₁ := join_left (L:=1) (j:=0) (x:=token (a.op q)) (y:=word x o 8) (by decide) below
    simp only [bit,Nat.one_mul,Nat.add_zero] at e₁
    exact e₁.trans (read h _ below).symm
  have e₁ := join_right (L:=1) (j:=0) (x:=token (a.op q)) (y:=word x o 8) (show 9≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at e₁
  rw [e₁,takeWord _ _ _ _ (by omega),show o+↑(i-9:Nat)=o-9+↑i by omega]

theorem pulse (h : At a q x o) :
    Rule30.run x 8 (o-1)=call (a.op q) (word x o 8) := by
  have e₁ := clock _ _ _ _ (cone h) 8 0 (by decide)
  rw [show o-9+↑(0:Nat)+↑(8:Nat)=o-1 by omega] at e₁
  exact e₁.symm.trans (chart (a.op q).m (a.op q).u ⟨word x o 8,pack_lt _ _⟩)

theorem area (h : At a q x o) (e : East x o w) (i : Nat) :
    (join 1 9 (token (a.op q)) w).testBit i=x (o-9+↑i) := by
  by_cases below : i<9
  · have e₁ := join_left (L:=1) (j:=0) (x:=token (a.op q)) (y:=w) (by decide) below
    simp only [bit,Nat.one_mul,Nat.add_zero] at e₁
    exact e₁.trans (read h _ below).symm
  have e₁ := join_right (L:=1) (j:=0) (x:=token (a.op q)) (y:=w) (show 9≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at e₁
  rw [e₁,←e,show o+↑(i-9:Nat)=o-9+↑i by omega]

theorem move (h : At a q x o) (e : East x o w) :
    East (Rule30.run x 8) (o-1) (transfer (a.op q) w) := by
  intro i
  have e₁ := clock _ _ _ (i+17) (fun j _ => area h e j) 8 i (by omega)
  rw [show o-9+↑i+↑(8:Nat)=o-1+↑i by omega] at e₁
  exact e₁.symm

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
