import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualPairField

/-! Uniform flight for either record. The six-bit packet has a
period dividing eight while the two eastern inputs are both low. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair

def advance (v : Six) (f : Bool × Bool) : Six :=
  let (d,b,c,w,y,z) := v
  (localRule d f.1 f.2,localRule b d f.1,localRule c b d,
    localRule w c b,localRule y w c,localRule z y w)

def lane (x : Row) (t i : Nat) := atSix (Rule30.run x i) (site t+↑i)

theorem step (x : Row) (t i : Nat) :
    lane x t (i+1)=advance (lane x t i) (flank (Rule30.run x i) (site t+↑i)) := by
  rw [lane,Rule30.run,show site t+↑(i+1:Nat)=site t+↑i+1 by omega,lane]
  generalize Rule30.run x i=y
  generalize site t+↑i=z
  unfold atSix Rule30.step advance flank
  rw [show z+1-1=z by omega,show z+1-2=z-1 by omega,show z+1-3=z-2 by omega,
    show z+1-4=z-3 by omega,show z+1-5=z-4 by omega,show z+1+1=z+2 by omega,
    show z-1+1=z by omega,show z-1-1=z-2 by omega,
    show z-2-1=z-3 by omega,show z-2+1=z-1 by omega,
    show z-3-1=z-4 by omega,show z-3+1=z-2 by omega,
    show z-4-1=z-5 by omega,show z-4+1=z-3 by omega]

def free (v : Six) : Nat → Six
  | 0 => v
  | i+1 => advance (free v i) (false,false)

private theorem period : ∀s p e r : Bool, free (code s p e r) 8=code s p e r := by
  decide +kernel

private theorem again (s p e r : Bool) (i : Nat) :
    free (code s p e r) (8+i)=free (code s p e r) i := by
  induction i with
  | zero => exact period _ _ _ _
  | succ i ih => rw [show 8+(i+1)=8+i+1 by omega,free,ih,free]

private theorem reduce (s p e r : Bool) (m i : Nat) :
    free (code s p e r) (8*m+i)=free (code s p e r) i := by
  induction m with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ m ih => rw [show 8*(m+1)+i=8+(8*m+i) by omega,again,ih]

theorem cruise {x : Row} {s p e r : Bool} {a : Nat} (h : holds x s a p e r)
    (i : Nat) (l : i+4≤tick s a) :
    lane x (tick s a) i=free (code s p e r) i := by
  induction i with
  | zero =>
    rw [lane,Rule30.run,Int.natCast_zero,Int.add_zero,h.2]
    rfl
  | succ i ih => rw [step,blankField h.1 _ (by omega),ih (by omega),free]

def coast (s : Bool) (a : Nat) := 8*(2*a)+(if s then 15-4 else 9-4)

theorem timeEq (s : Bool) (a : Nat) : coast s a+4=tick s a := by
  cases s <;> simp [coast,tick] <;> omega

def arrival (s p e r : Bool) : Six := (true,true,true,!p,(if s then e else !(p ^^ e)),r ^^ (if s then p || e else p && !e))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀s p e r : Bool,
    let v := free (code s p e r) (if s then 15-4 else 9-4)
    let a := advance v (true,true)
    let b := advance a (false,false)
    let c := advance b (true,true)
    advance c (false,false)=arrival s p e r := by decide +kernel

theorem landed {x : Row} {s p e r : Bool} {a : Nat} (h : holds x s a p e r) :
    lane x (tick s a) (tick s a)=arrival s p e r := by
  let i := coast s a
  have eq : i+4=tick s a := timeEq _ _
  have m : tick s a%2=1 := by cases s <;> simp [tick] <;> omega
  obtain ⟨u,v,w,y⟩ := endField h.1 true m i eq
  dsimp only at u v w y
  have b : lane x (tick s a) (i+4)=arrival s p e r := by
    rw [step x _ (i+3),step x _ (i+2),step x _ (i+1),step x _ i,u,v,w,y,cruise h _ (by omega)]
    unfold i coast
    rw [reduce]
    exact checked _ _ _ _
  rw [eq] at b
  exact b

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair
