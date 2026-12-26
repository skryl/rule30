import Rule30.SuccinctWestCubeCounterTriple

/-! The enable pulse and sign command meet at five adjacent cells.
The next ordinary Rule 30 update applies their product to the third
operand at site zero. An independent detector observes five zeros. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 7800000
set_option maxRecDepth 16000
attribute [local irreducible] Rule30.run

def near (up q c : Bool) := evolve (Transport.pulse 35 25 (landed up q c)) 338

theorem early : ∀up q c,∀j : Fin 34,¬∀i : Fin 5,
    (evolve (near up q c) j.val).testBit (35-j.val+i.val)=false := by
  decide +kernel

theorem table : ∀up q c,∀i : Fin 6,(evolve (near up q c) 34).testBit i.val=
    (if i.val=0 then c else up && q) := by
  decide +kernel

variable {x : Row} {up q c : Bool}

theorem last (h : Ready x (-90957) up q c) (j i : Nat) (l : j≤34) (z : i<6) :
    run x (90922+j) (-1+↑i)=(evolve (near up q c) j).testBit (34-j+i) := by
  rw [near,←Dock.evolve_add,←Transport.probe (move h) (by decide) _ _ (by omega),
    ←run_add,show 90584+(338+j)=90922+j by omega,
    show -90957+90584+↑(338+j:Nat)+↑(34-j+i:Nat)= -1+↑i by omega]

theorem approach (h : Ready x (-90957) up q c) (t : Nat) (l : t<90956) :
    ¬Dock.alarm.fires (run x t) := by
  by_cases d : t<90922
  · apply Dock.prior (3+↑(25:Nat)-(-90957+↑(35:Nat)))
    exact fun _ a => Transport.east h _ (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
  rw [Dock.fires]
  intro e
  apply early up q c ⟨j,by omega⟩
  intro i
  have w := last h j (i.val+1) (by omega) (by omega)
  rw [show (-1:Int)+↑(i.val+1:Nat)=↑i.val by omega,
    show 34-j+(i.val+1)=35-j+i.val by omega] at w
  exact w.symm.trans (e i.val i.isLt)

theorem cell (h : Ready x (-90957) up q c) (i : Fin 6) :
    run x 90956 (-1+↑i.val)=
    (if i.val=0 then c else up && q) := by
  have a := last h 34 i.val (by decide) i.isLt
  rw [Nat.sub_self,Nat.zero_add] at a
  exact a.trans (table up q c i)

theorem contact (h : Ready x (-90957) up q c) :
    run x 90956 (-1)=c ∧ run x 90956 0=(up && q) ∧ run x 90956 1=(up && q) := by
  exact ⟨cell h ⟨0,by decide⟩,cell h ⟨1,by decide⟩,cell h ⟨2,by decide⟩⟩

theorem read (h : Ready x (-90957) up q c) :
    Dock.alarm.fires (run x 90956) ↔ (up && q)=false := by
  rw [Dock.fires]
  constructor
  · exact fun f => (contact h).2.1.symm.trans (f 0 (by decide))
  intro z i l
  have a := cell h ⟨i+1,by omega⟩
  dsimp only at a
  rw [show (-1:Int)+↑(i+1:Nat)=↑i by omega,if_neg (by omega),z] at a
  exact a

theorem write (h : Ready x (-90957) up q c) :
    run x 90957 0=(c ^^ (up && q)) := by
  obtain ⟨u,v,w⟩ := contact h
  rw [show 90957=90956+1 by decide,Rule30.run,Rule30.step,
    show (0:Int)-1= -1 by decide,show (0:Int)+1=1 by decide,u,v,w,localRule,Bool.or_self]

theorem copies (h : Ready x (-90957) up q c) (i : Nat) (l : i<5) :
    run x 90956 ↑i=(up && q) := by
  have a := cell h ⟨i+1,by omega⟩
  dsimp only at a
  rw [show (-1:Int)+↑(i+1:Nat)=↑i by omega,if_neg (by omega)] at a
  exact a

theorem delayed (h : Ready x (-90957) true true c) :
    Dock.alarm.fires (run x 90957) ↔ c=true := by
  rw [Dock.fires]
  constructor
  · intro f
    have a := (write h).symm.trans (f 0 (by decide))
    cases c <;> first | rfl | contradiction
  intro e i l
  by_cases a : i=0
  · rw [a,Int.natCast_zero,write h,e]
    rfl
  rw [show 90957=90956+1 by decide,Rule30.run,Rule30.step,
    show (↑i:Int)-1=↑(i-1:Nat) by omega,copies h _ (by omega),copies h _ l]
  rfl

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
