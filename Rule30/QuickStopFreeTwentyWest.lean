import Rule30.QuickStopFreeTwentyPack

/-! Reconstruct the initial interval through site 3 from
seventeen ticks of the prescribed column and its neighbor. -/
namespace Rule30.Quick.Stop.Free.Port.Lag20

variable {x : Row} {u i j t : Nat}

theorem inverse (x : Row) (t : Nat) (k : Int) :
    run x t (k-1)=
    (run x (t+1) k ^^ (run x t k || run x t (k+1))) := by
  rw [run,step,localRule]
  cases run x t (k-1) <;> cases run x t k <;> cases run x t (k+1) <;> decide

private theorem shift (t i : Nat) : width+(width*t+i)=width*(t+1)+i := by
  unfold width;omega

theorem recover (h : Cycles x) (m : Match x u i) (l : i<width) (d : j+t<18) :
    (column u j).testBit (width*t+i)=run x t (20-↑j) := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    match j with
    | 0 =>
      rw [wall _ _ (by omega) l,period h m (by omega)]
      rfl
    | 1 =>
      rw [column,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,shift,
        wall _ _ (by omega) l,wall _ _ (by omega) l,margin _ _ (by omega) l,
        period h m (by omega),period h m (by omega),edge h m (by omega)]
      have v : ∀ a b : Bool,(a || !a && b)=(a || b) := by decide
      rw [v]
      exact (inverse x t 20).symm
    | j+2 =>
      rw [column,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,shift,
        ih (j+1) (by omega) (by omega),ih (j+1) (by omega) (by omega),ih j (by omega) (by omega)]
      rw [show (20:Int)-↑(j+2:Nat)=(20-↑(j+1:Nat))-1 by omega,inverse,
        show (20:Int)-↑(j+1:Nat)+1=20-↑j by omega]

set_option exponentiation.threshold 10000

theorem initial (h : Cycles x) (m : Match x u i) (l : i<width) (d : j<18) :
    (cell u 0 j).testBit i=x (20-↑j) := by
  have w : i<9072 := l
  rw [get _ _ _ l,row,base,Nat.testBit_or,Nat.testBit_shiftLeft,
    decide_eq_false (show ¬width*j+i≥18*width by unfold width;omega),
    Bool.false_and,Bool.or_false,
    gathered (fun k => column u k &&& allBits) (fun _ => limited _) l,if_pos d,block _ l]
  have e := recover (j:=j) (t:=0) h m l (by omega)
  rwa [Nat.mul_zero,Nat.zero_add,run] at e

end Rule30.Quick.Stop.Free.Port.Lag20
