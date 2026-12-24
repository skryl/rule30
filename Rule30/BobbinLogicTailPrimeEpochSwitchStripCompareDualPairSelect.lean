import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualPairGate

/-! The first of two arriving records undergoes a controlled-controlled
NOT on its target. The branch and both controls survive in neighbouring
cells with a fixed four-bit decoding. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair

def branch (a b : Nat) := decide (b<a)

def chosen (a b : Nat) (p q : Bool) := if a≤b then p else q

def time (a b : Nat) := tick (branch a b) (min a b)

def decode (w : Four) : Four :=
  let (z,c,d,k) := w
  let s := !k
  let p := d ^^ s
  (s,p,if s then c else (!c) ^^ p,z)

def undo (w : Four) : Four :=
  let (s,p,e,z) := decode w
  (s,p,e,z ^^ (p && e))

theorem decoded (s p e r : Bool) :
    decode (output s p e r)=(s,p,e,r ^^ (p && e)) ∧
    undo (output s p e r)=(s,p,e,r) := by
  cases s <;> cases p <;> cases e <;> cases r <;> exact ⟨rfl,rfl⟩

theorem winning (a b : Nat) (p e r q f u : Bool) :
    holds (input a b p e r q f u) (branch a b) (min a b)
      (chosen a b p q) (chosen a b e f) (chosen a b r u) := by
  unfold branch chosen
  by_cases h : a≤b
  · rw [if_pos h,if_pos h,if_pos h,decide_eq_false (by omega),Nat.min_eq_left h]
    exact aFirst _ _ _ _ _ _ _ _ h
  rw [if_neg h,if_neg h,if_neg h,decide_eq_true (by omega),Nat.min_eq_right (by omega)]
  exact bFirst _ _ _ _ _ _ _ _ (by omega)

theorem timing (a b : Nat) : time a b=min (16*a+9) (16*b+15) := by
  unfold time tick branch
  by_cases h : a≤b
  · rw [decide_eq_false (by omega),Nat.min_eq_left h]
    change 16*a+9=_
    omega
  rw [decide_eq_true (by omega),Nat.min_eq_right (by omega)]
  change 16*b+15=_
  omega

theorem trigger (a b : Nat) (p e r q f u : Bool) :
    let x := input a b p e r q f u
    let t := time a b
    (∀i,i<t → selector x i=false) ∧ selector x t=true ∧ data x t=branch a b := by
  have h := winning a b p e r q f u
  exact ⟨(encounter h).1,(encounter h).2.1,(headerAt h).1⟩

theorem run (a b : Nat) (p e r q f u : Bool) :
    let x := input a b p e r q f u
    let t := time a b
    let s := branch a b
    let m := chosen a b p q
    let n := chosen a b e f
    let v := chosen a b r u
    firstWrite x t=false ∧ dock x t=(m,false,!s,true) ∧
      secondDock x t=middle s m n v ∧ readout x t=output s m n v := by
  have g := transfer (winning a b p e r q f u)
  dsimp only at g
  have x := Prod.mk.inj g
  have y := Prod.mk.inj x.2
  exact ⟨x.1,y.1,Prod.mk.inj y.2⟩

theorem toffoli (a b : Nat) (p e r q f u : Bool) :
    let x := input a b p e r q f u
    let t := time a b
    let s := branch a b
    let m := chosen a b p q
    let n := chosen a b e f
    let v := chosen a b r u
    (readout x t).1=(v ^^ (m && n)) ∧
    decode (readout x t)=(s,m,n,v ^^ (m && n)) ∧
    undo (readout x t)=(s,m,n,v) := by
  dsimp only
  rw [(run a b p e r q f u).2.2.2]
  exact ⟨rfl,decoded _ _ _ _⟩

theorem localRead (x : Row) (t : Nat) :
    let i : Int := -2-↑t
    let y := Rule30.run x (t+4)
    readout x t=(y (i-2),y (i-1),y i,y (i+1)) := by
  dsimp only [readout,port]
  rw [show (-2:Int)-↑(t+4:Nat)+2= -2-↑t-2 by omega,
    show (-2:Int)-↑(t+4:Nat)+3= -2-↑t-1 by omega,
    show (-2:Int)-↑(t+4:Nat)+4= -2-↑t by omega,
    show (-2:Int)-↑(t+4:Nat)+5= -2-↑t+1 by omega]

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair
