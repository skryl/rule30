import Rule30.SuccinctWestCubeCounterClean

/-! At the chosen receiver the moving clock crosses 382 cells to the
west. The first possible arrival of five zeros is at tick 30993.
On rejection and with initial register three, all seven sites at
the low end of the observed packet are then on an alternating stripe. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Receiver
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 17000000
set_option maxRecDepth 18000
attribute [local irreducible] Rule30.run

def near (q : Bool) (b : Fin 4) := evolve (data true q b) 418

theorem early : ∀q b,∀j : Fin 23,¬∀i : Fin 5,
    (evolve (near q b) j.val).testBit (29-j.val+i.val)=false := by
  decide +kernel

theorem arrival : ∀q b,
    (evolve (near q b) 23).testBit 6=(!q) ∧
    ((∀i : Fin 5,(evolve (near q b) 23).testBit (6+i.val)=false) ↔ q=true) := by
  decide +kernel

theorem stripe : ∀i : Fin 7,(evolve (near false 3) 23).testBit i.val=Dock.stripe (-6+↑i.val) := by
  decide +kernel

variable {x : Row} {q : Bool} {b : Fin 4}

theorem last (h : Register x (-30993) true q b) (j i : Nat) (l : j≤23) (z : i<11) :
    run x (30970+j) (-6+↑i)=(evolve (near q b) j).testBit (23-j+i) := by
  rw [near,data,←Dock.evolve_add,←Transport.probe (checkpoint h) (by decide) _ _ (by omega),
    ←run_add,show 30552+(418+j)=30970+j by omega,
    show -30993-6+30552+↑(418+j:Nat)+↑(23-j+i:Nat)= -6+↑i by omega]

theorem cell (h : Register x (-30993) true q b) (j i : Nat) (l : j≤23) (z : i<5) :
    run x (30970+j) ↑i=(evolve (near q b) j).testBit (29-j+i) := by
  have w := last h j (6+i) l (by omega)
  rw [show (-6:Int)+↑(6+i:Nat)=↑i by omega,show 23-j+(6+i)=29-j+i by omega] at w
  exact w

theorem approach (h : Register x (-30993) true q b) (t : Nat) (l : t<30993) :
    ¬Dock.alarm.fires (run x t) := by
  by_cases d : t<30970
  · apply Dock.prior (3+↑(25:Nat)-(-30993+↑(23:Nat)))
    exact fun _ a => Transport.east h.2 _ (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
  rw [Dock.fires]
  intro e
  apply early q b ⟨j,by omega⟩
  intro i
  exact (cell h j i.val (by omega) i.isLt).symm.trans (e i.val i.isLt)

theorem read (h : Register x (-30993) true q b) :
    run x 30993 0=(!q) ∧ (Dock.alarm.fires (run x 30993) ↔ q=true) := by
  have a (i : Nat) (l : i<5) :
      run x 30993 ↑i=(evolve (near q b) 23).testBit (6+i) := cell h 23 i (by decide) l
  refine ⟨(a 0 (by decide)).trans (arrival q b).1,?_⟩
  rw [Dock.fires,←(arrival q b).2]
  exact ⟨fun f i => (a _ i.isLt).symm.trans (f _ i.isLt),
    fun f i l => (a i l).trans (f ⟨i,l⟩)⟩

theorem band (h : Register x (-30993) true false 3) (i : Int) (l : -6≤i) (u : i≤0) :
    run x 30993 i=Dock.stripe i := by
  let j : Fin 7 := ⟨(i+6).toNat,by omega⟩
  rw [show i= -6+↑j.val by unfold j;dsimp;omega]
  have a := last h 23 j.val (by decide) (by omega)
  rw [Nat.sub_self,Nat.zero_add] at a
  exact a.trans (stripe j)

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Receiver
