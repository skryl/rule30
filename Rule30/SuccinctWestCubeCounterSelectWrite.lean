import Rule30.SuccinctWestCubeCounterSelect

/-! At the contact the first target is c. The next target is one
cell farther west. Two steps suffice to XOR c AND the product into
this second target. Its actual incoming value gives a selector in
the four independent launch variables. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Selector
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 7800000
set_option maxRecDepth 15000
attribute [local irreducible] Rule30.run

variable {x : Row} {k : Nat} {up q c r : Bool}

theorem input (h : Ready x (-90957) up q c r) :
    run x 90956 (-2)=(r ^^ (c || (up && !q))) := by
  have a : ∀up q c r,
      (evolve (Transport.pulse 36 25 (landed up q c r)) 372).testBit 0=
      (r ^^ (c || (up && !q))) := by decide +kernel
  have z := Transport.probe (move h) (by decide) 372 0 (by decide)
  rw [←run_add,show 90584+372=90956 by decide,
    show (-90957:Int)-1+90584+↑(372:Nat)+↑(0:Nat)= -2 by decide] at z
  exact z.trans (a up q c r)

theorem localWrite {a : Bool} (u : x (-1)=c) (v : x 0=a) (w : x 1=a) (z : x 2=a) :
    run x 1 0=(c ^^ a) ∧ run x 2 0=(x (-2) ^^ (c && a)) := by
  have f : run x 1 0=(c ^^ a) := by
    rw [Rule30.run,Rule30.run,Rule30.step,show (0:Int)-1= -1 by decide,show (0:Int)+1=1 by decide,
      u,v,w,localRule,Bool.or_self]
  have g : run x 1 1=false := by
    rw [Rule30.run,Rule30.run,Rule30.step,show (1:Int)-1=0 by decide,show (1:Int)+1=2 by decide,
      v,w,z,localRule,Bool.or_self,Bool.xor_self]
  have l : run x 1 (-1)=(x (-2) ^^ (c || a)) := by
    rw [Rule30.run,Rule30.run,Rule30.step,show (-1:Int)-1= -2 by decide,
      show (-1:Int)+1=0 by decide,u,v,localRule]
  refine ⟨f,?_⟩
  rw [Rule30.run,Rule30.step,show (0:Int)-1= -1 by decide,show (0:Int)+1=1 by decide,
    l,f,g,localRule]
  cases c <;> cases a <;> cases x (-2) <;> rfl

theorem second (h : Triple.Ready x (Triple.left k) up q c) :
    run x (Triple.date k+2) 0=(run x (Triple.date k) (-2) ^^ (c && (up && q))) := by
  have a := Triple.arrive h
  have z := Triple.contact a
  rw [Triple.date,run_add,run_add]
  exact (localWrite z.1 z.2.1 z.2.2 (Triple.copies a 2 (by decide))).2

theorem select (h : Ready x (Triple.left (2*k)) up q c r) :
    run x (Triple.date (2*k)+2) 0=(r ^^ (if up then !q else c)) := by
  rw [second h.1,Triple.date,run_add,input (cycle h)]
  cases up <;> cases q <;> cases c <;> cases r <;> rfl

theorem guard (k : Nat) (up q c : Bool) :
    Ready (Triple.board (2*k) up q c) (Triple.left (2*k)) up q c true := by
  let j := Triple.left (2*k)-1
  let y := Triple.board (2*k) true true false
  have a : Ready y (Triple.left (2*k)) true true false (y j) :=
    ⟨Triple.start _ _ _ _,rfl⟩
  have z := input (cycle a)
  rw [←run_add,←Triple.date] at z
  have t := Triple.lock (2*k) (-2) (by decide)
  change run y (Triple.date (2*k)) (-2)=true at t
  rw [t] at z
  refine ⟨Triple.start _ _ _ _,?_⟩
  have b : Triple.board (2*k) up q c j=y j := by
    unfold y
    rw [Triple.board,Triple.board,if_pos (by unfold j;omega),if_pos (by unfold j;omega)]
  exact b.trans (by simpa using z.symm)

theorem sameOrbit (k : Nat) (up q c : Bool) :
    let x := Triple.board (2*k) up q c
    let t := Triple.date (2*k)
    run x (t+1) 0=(c ^^ (up && q)) ∧ run x (t+2) 0=(if up then q else !c) ∧
    (Dock.alarm.eventually x ↔ (up && q && !c)=false) := by
  dsimp only
  refine ⟨(Triple.report (Triple.start _ _ _ _)).2,?_,Triple.alarm _ _ _ _⟩
  rw [select (guard k up q c)]
  cases up <;> cases q <;> cases c <;> rfl

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Selector
