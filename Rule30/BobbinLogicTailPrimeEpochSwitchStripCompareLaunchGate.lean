import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareLaunchApproach

/-! The first comparison write and two independent distant operands
meet on a single autonomous orbit. Every intervening tick uses its
predecessor. The terminal gate is nonlinear in the program and selector. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem table : ∀s d b : Bool,
    let z := Packet.evolve (approach s d b) 4
    (z.testBit 0,z.testBit 1,z.testBit 2)=(b,d,s) := by decide

theorem arriving (s d b : Bool) (n : Nat) :
    let x := Rule30.run (row s d b n) (ticks n)
    let i := site n
    x (i-2)=b ∧ x (i-1)=d ∧ x i=s := by
  have g := (contact s d b n).after (m:=3) 4 (by decide)
  rw [←run_add,show 35+gap n+4=ticks n by unfold gap ticks;omega,
    show moving n (gap n)-1+↑(4:Nat)=site n-2 by unfold moving gap selectorAt site;omega] at g
  have a := g 0 (by decide)
  have k := g 1 (by decide)
  have l := g 2 (by decide)
  rw [show site n-2+↑(0:Nat)=site n-2 by omega] at a
  rw [show site n-2+↑(1:Nat)=site n-1 by omega] at k
  rw [show site n-2+↑(2:Nat)=site n by omega] at l
  have g₀ := table s d b
  exact ⟨a.symm.trans (congrArg Prod.fst g₀),k.symm.trans (congrArg (fun u => u.2.1) g₀),
    l.symm.trans (congrArg (fun u => u.2.2) g₀)⟩

theorem path (s d b : Bool) (n j : Nat) (l : 17+j<ticks n) :
    let x := Rule30.run (row s d b n) (17+j)
    let i : Int := 16-↑j
    x (i-1)=false ∧ Rule30.step x (i-1)=(x (i-2) ^^ x i) := by
  have f := cone (untouched s d b n) (17+j) (16-↑j-1)
    (by unfold ticks at l;unfold selectorAt;omega)
  have g := f.trans (link s j).1
  dsimp only
  rw [Rule30.step,show (16:Int)-↑j-1-1=16-↑j-2 by omega,
    show (16:Int)-↑j-1+1=16-↑j by omega,localRule,g,Bool.false_or]
  exact ⟨rfl,rfl⟩

theorem gate (s d b : Bool) (n : Nat) :
    let x := row s d b n
    let a := Rule30.run x 4 4
    let r := Rule30.run x 17 16
    let y := Rule30.run x (ticks n)
    let i := site n
    a=(!s) ∧ r=(!a) ∧ y i=r ∧ y (i-2)=b ∧ y (i-1)=d ∧
      Rule30.run x (ticks n+1) (i-1)=(b ^^ (d || r)) := by
  have g := starts s d b n
  have f : Rule30.run (row s d b n) 4 4=(!s) := by
    have p : Rule30.run (row s d b n) 4 4=(state s).test :=
      congrArg (fun z => z.2.2) (compare g)
    rw [p];cases s <;> rfl
  have h : Rule30.run (row s d b n) 17 16=(!Rule30.run (row s d b n) 4 4) :=
    (writes g rfl).2.1.trans (Bool.false_xor _)
  obtain ⟨p,q,u⟩ := arriving s d b n
  dsimp only
  rw [h,f,Bool.not_not,p,q,u,Rule30.run,Rule30.step,
    show site n-1-1=site n-2 by omega,show site n-1+1=site n by omega,p,q,u]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem remote (s d b : Bool) (n : Nat) :
    Rule30.run (row s d b n) (ticks n+1) (site n-1)=(b ^^ (d || s)) := by
  have g := gate s d b n
  dsimp only at g
  rw [g.2.2.2.2.2,g.2.1,g.1,Bool.not_not]

theorem concurrent (s d b : Bool) (m : Nat) :
    let n := 64*m
    let x := row s d b n
    installed (Rule30.run x (256*m)) (256*↑m) ((state s).series m) ∧
      256*m<ticks n ∧ Rule30.run x (ticks n+1) (site n-1)=(b ^^ (d || s)) := by
  have h := repeated (starts s d b (64*m)) m
  rw [Int.zero_add] at h
  exact ⟨h,by dsimp only [ticks];omega,remote _ _ _ _⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch
