import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareTimerOrbit

/-! The comparison is used by a physical XOR at the boundary.
The old target is present immediately before the write. The result
and comparison return as the target and program of the next round. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer

variable {x : Row} {i : Int} {u : State}

theorem loaded (h : installed x i u) :
    x (i-1)=u.target ∧ x i=u.program ∧ x (i+2)=u.zero ∧ x (i+8)=u.hold := by
  have b := h 0
  have s := h 1
  have r := h 3
  have c := h 9
  rw [show i-1+↑(0:Nat)=i-1 by omega] at b
  rw [show i-1+↑(1:Nat)=i by omega] at s
  rw [show i-1+↑(3:Nat)=i+2 by omega] at r
  rw [show i-1+↑(9:Nat)=i+8 by omega] at c
  exact ⟨b,s,r,c⟩

private theorem localWrite (y : Row) (j : Int) (b a : Bool)
    (h : (y (j-1),y j,y (j+1),y (j+2))=(b,!a,false,true)) :
    Rule30.step y j=(b ^^ !a) ∧ Rule30.step y (j+1)=a := by
  have p : y (j-1)=b := congrArg Prod.fst h
  have q : y j=(!a) := congrArg (fun z => z.2.1) h
  have r : y (j+1)=false := congrArg (fun z => z.2.2.1) h
  have s : y (j+2)=true := congrArg (fun z => z.2.2.2) h
  rw [Rule30.step,Rule30.step,show j+1-1=j by omega,show j+1+1=j+2 by omega,p,q,r,s]
  cases a <;> cases b <;> decide

theorem writes (h : installed x i u) (g : u.hold=false) :
    let t := u.gate
    let a := Rule30.run x 4 (i+4)
    Rule30.run x t (i+↑t-1)=u.target ∧
      Rule30.run x (t+1) (i+↑t)=(u.target ^^ !a) ∧
      Rule30.run x (t+1) (i+↑t+1)=a := by
  have f : Rule30.run x 4 (i+4)=u.test := congrArg (fun z => z.2.2) (compare h)
  dsimp only
  rw [f]
  exact ⟨congrArg Prod.fst (contact h g),localWrite _ _ _ _ (contact h g)⟩

theorem retainedWrite (h : installed x i u) (g : u.hold=false) :
    let t := u.gate
    let b := Rule30.run x (t+1) (i+↑t)
    let a := Rule30.run x (t+1) (i+↑t+1)
    Rule30.run x 256 (i+255)=b ∧ Rule30.run x 256 (i+256)=a := by
  have f : Rule30.run x 4 (i+4)=u.test := congrArg (fun z => z.2.2) (compare h)
  have l := loaded (reload h)
  rw [show i+256-1=i+255 by omega] at l
  dsimp only
  rw [l.1,l.2.1,(writes h g).2.1,(writes h g).2.2,f]
  exact ⟨(u.running g).2.2.2,(u.running g).1⟩

theorem feedback (h : installed x i u) :
    let d := Rule30.run x 9 (i+11)
    let a := Rule30.run x 19 (i+19)
    let y := Rule30.run x 256
    let j := i+256
    y (j+2)=d ∧ y j=a ∧ u.next.release=(if d then 9 else 17) ∧
      triple y j 0=(d,false,a ^^ d) ∧
      (d=false → triple y (j+8) 8=(true,false,!a)) := by
  have r := reload h
  have l := loaded r
  dsimp only
  rw [(controls h).1,(controls h).2.2,l.2.2.1,l.2.1,compare r]
  exact ⟨rfl,rfl,rfl,rfl,fun g => delayed r g⟩

theorem cycle (h : installed x i u) (g : u.hold=false) (m : Nat) :
    let y := Rule30.run x (256*m)
    let j := i+256*↑m
    let t := (u.series m).gate
    let a := Rule30.run y 4 (j+4)
    let b := y (j-1)
    Rule30.run y t (j+↑t-1)=b ∧
      Rule30.run y (t+1) (j+↑t)=(b ^^ !a) ∧
      Rule30.run y 256 (j+255)=(b ^^ !a) ∧
      Rule30.run y 256 (j+256)=a ∧
      Rule30.run y 256 (j+258)=Rule30.run y 9 (j+11) := by
  have s := repeated h m
  have c : (u.series m).hold=false := (u.holdPin m).trans g
  have f := writes s c
  have p := retainedWrite s c
  have z := (feedback s).1
  rw [show i+256*↑m+256+2=i+256*↑m+258 by omega] at z
  dsimp only
  rw [(loaded s).1]
  exact ⟨f.1,f.2.1,p.1.trans f.2.1,p.2.trans f.2.2,z⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer
