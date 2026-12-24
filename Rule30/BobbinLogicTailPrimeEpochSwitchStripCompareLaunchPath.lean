import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareLaunch

/-! Every tick from the timer's first write, the immediately preceding
result is a physical input to the next write one site west. After
eighteen steps the two program choices have identical western data. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch

def pulse (s : Bool) (n : Nat) := Marker.grow (if s then 401 else 400) n

theorem advance (s : Bool) (n : Nat) :
    observation s (35+n)=(pulse s n).testBit := by
  have g := joined s
  rw [observation,Marker.physical] at g
  rw [observation,Marker.physical,Marker.plus,g,Marker.packed,pulse]

theorem four (s : Bool) (n : Nat) : pulse s (n+4)=pulse s n := by
  induction n with
  | zero => cases s <;> rfl
  | succ n ih =>
    have g : ∀m,pulse s (m+1)=Marker.grow (pulse s m) 1 := fun m => rfl
    rw [show n+1+4=n+4+1 by omega,g,ih,g n]

theorem phase (s : Bool) (k r : Nat) : pulse s (4*k+r)=pulse s r := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ k ih => rw [show 4*(k+1)+r=4*k+r+4 by omega,four,ih]

theorem fixed (s : Bool) (k : Nat) :
    observation s (35+4*k)=(if s then 401 else 400 : Nat).testBit := by
  rw [advance,←Nat.add_zero (4*k),phase]
  rfl

theorem selector (s : Bool) (n : Nat) : observation s (17+n) 1=false := by
  by_cases l : n<18
  · exact corridor s n l
  rw [show 17+n=35+(4*((n-18)/4)+(n-18)%4) by omega,advance,phase]
  have f : ∀c : Bool,∀r : Fin 4,(pulse c r.val).testBit 1=false := by decide +kernel
  exact f s ⟨(n-18)%4,by omega⟩

theorem link (s : Bool) (n : Nat) :
    let x := Rule30.run (seed s) (17+n)
    let i : Int := 16-↑n
    x (i-1)=false ∧ Rule30.step x (i-1)=(x (i-2) ^^ x i) := by
  have g := selector s n
  rw [observation,Marker.slice,
    show (33:Int)-↑(17+n:Nat)-↑(1:Nat)=16-↑n-1 by omega] at g
  dsimp only
  rw [Rule30.step,show (16:Int)-↑n-1-1=16-↑n-2 by omega,
    show (16:Int)-↑n-1+1=16-↑n by omega,localRule,g,Bool.false_or]
  exact ⟨rfl,rfl⟩

theorem fromGate (s : Bool) :
    let x := seed s
    let a := Rule30.run x 4 4
    a=(!s) ∧ Rule30.run x 16 15=false ∧ Rule30.run x 17 16=(!a) ∧
      Rule30.run x 256 255=(!a) ∧ Rule30.run x 256 256=a := by
  have g := loaded s
  have h := writes g rfl
  have f := retainedWrite g rfl
  have r : Rule30.run (seed s) 4 4=(!s) := by
    have z : Rule30.run (seed s) 4 4=(state s).test := congrArg (fun w => w.2.2) (compare g)
    rw [z]
    cases s <;> rfl
  dsimp only
  have t : Rule30.run (seed s) 17 16=(!Rule30.run (seed s) 4 4) :=
    h.2.1.trans (Bool.false_xor _)
  exact ⟨r,h.1,t,f.1.trans t,f.2.trans h.2.2⟩

theorem far (s : Bool) (k : Nat) :
    let x := seed s
    let j : Int := -2-4*↑k
    let y := Rule30.run x (35+4*k)
    y j=Rule30.run x 17 16 ∧ y j=(!Rule30.run x 4 4) ∧
      y (j-1)=false ∧ y (j-2)=false := by
  have f (n : Nat) :
      Rule30.run (seed s) (35+4*k) (-2-4*↑k-↑n)=(if s then 401 else 400 : Nat).testBit n := by
    rw [←fixed s k,observation,Marker.slice,show (33:Int)-↑(35+4*k:Nat)-↑n= -2-4*↑k-↑n by omega]
  have g := f 0
  rw [Int.natCast_zero,Int.sub_zero] at g
  dsimp only
  rw [g,(fromGate s).2.2.1,(fromGate s).1]
  refine ⟨?_,?_,?_,?_⟩
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> exact f 1
  cases s <;> exact f 2

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch
