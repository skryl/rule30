import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDual

/-! On the ray carrying the leading high, the two eastern neighbours
of the four bits are known all the way through arrival, independently
of any other record farther west. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual

def flank (x : Row) (i : Int) := (x (i+1),x (i+2))

private theorem sameRead (t : Nat) : read base t=read (word (literal false) 0) t := by
  have h : Marker.slice base (-3) 0=Marker.slice (word (literal false) 0) (-3) 0 := by
    funext j
    rw [Marker.slice,Marker.slice,Rule30.run,Rule30.run,base,header,if_pos (by omega)]
  rw [read,read,Marker.physical,Marker.physical (word (literal false) 0),h]

theorem waiting {x : Row} {t : Nat} {p : Bool} (h : marked x t p)
    (i : Nat) (l : i<t) : gate x i=idle i := by
  have g := cone h.1 i
  unfold site at g
  have f : gate x i=gate base i := by
    rw [sensors,sensors]
    exact Prod.ext (g _ (by omega)) (g _ (by omega))
  rw [f,←quiet (literal false),gate,gate,sameRead]

private theorem period (k : Nat) :
    Marker.grow 200 k=(if k%2=1 then 222 else 200) := by
  have two (n : Nat) : Marker.grow 200 (2*n)=200 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,Marker.grow,Marker.grow,ih]
      rfl
  by_cases h : k%2=1
  · rw [if_pos h,show k=2*(k/2)+1 by omega,Marker.grow,two]
    rfl
  rw [if_neg h,show k=2*(k/2) by omega,two]

theorem readBase (t : Nat) :
    read base t=(if t%2=1 then 222 else 200 : Nat).testBit := by
  have h := installed (literal false)
  unfold read at h
  rw [sameRead,read,Marker.physical,h,Marker.packed,period]

theorem neighbours {x : Row} {t : Nat} {p : Bool} (h : marked x t p)
    (i m : Nat) (l : t=i+m+1) :
    flank (Rule30.run x i) (site t+↑i)=(read base i (2*m+1),read base i (2*m)) := by
  have g := cone h.1 i
  rw [flank,g _ (by omega),g _ (by omega)]
  unfold read Marker.slice site
  rw [show (-3:Int)-2*↑t+↑i+1= -3-↑i-↑(2*m+1:Nat) by omega,
    show (-3:Int)-2*↑t+↑i+2= -3-↑i-↑(2*m:Nat) by omega]

theorem openField {x : Row} {t : Nat} {p : Bool} (h : marked x t p)
    (i : Nat) (l : i+5≤t) :
    flank (Rule30.run x i) (site t+↑i)=(false,false) := by
  have f (k : Nat) (a : 8≤k) : read base i k=false := by
    rw [readBase]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show (if i%2=1 then 222 else 200 : Nat)<2^8 by split <;> decide)
      (Nat.pow_le_pow_right (by decide) a))
  rw [neighbours h i (t-i-1) (by omega),f _ (by omega),f _ (by omega)]

theorem terminalField {x : Row} {t : Nat} {p : Bool} (h : marked x t p)
    (a : t%2=1) (i : Nat) (l : i+4=t) :
    let u (k : Nat) := flank (Rule30.run x k) (site t+↑k)
    u i=(true,true) ∧ u (i+1)=(false,false) ∧
      u (i+2)=(true,true) ∧ u (i+3)=(false,false) := by
  dsimp only
  rw [neighbours h i 3 (by omega),neighbours h (i+1) 2 (by omega),
    neighbours h (i+2) 1 (by omega),neighbours h (i+3) 0 (by omega),
    readBase,readBase,readBase,readBase,
    if_pos (show i%2=1 by omega),if_neg (show ¬(i+1)%2=1 by omega),
    if_pos (show (i+2)%2=1 by omega),if_neg (show ¬(i+3)%2=1 by omega)]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual
