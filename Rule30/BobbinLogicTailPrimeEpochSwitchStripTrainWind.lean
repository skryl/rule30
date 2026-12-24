import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainPhysical

/-! Replacing the finite train by a fixed periodic western exterior
lets the migrating register run forever. The growing eastern word
and the register are on the same row at every pass. -/
namespace Rule30.WriteChain.Strip.Head.Train

def field (v : Word) (i : Int) :=
  if i<0 then decide (i%4=3) else atBit v i.toNat

private theorem atCar (v : Word) (j : Int) :
    field (car++v) (j+4)=field v j := by
  by_cases l : j< -4
  · rw [field,field,if_pos (by omega),if_pos (by omega),show (j+4)%4=j%4 by omega]
  by_cases h : 0≤j
  · rw [field,field,if_neg (by omega),if_neg (by omega),show (j+4).toNat=j.toNat+4 by omega]
    rfl
  rcases (show j= -4 ∨ j= -3 ∨ j= -2 ∨ j= -1 by omega) with rfl|rfl|rfl|rfl <;> rfl

theorem atField (v : Word) (n : Nat) (j : Int) :
    field (line n v) (j+12*↑n)=field v j := by
  induction n with
  | zero => rw [show j+12*↑(0:Nat)=j by omega];rfl
  | succ n ih =>
    rw [line,unit,List.append_assoc,List.append_assoc,
      show j+12*↑(n+1:Nat)=j+12*↑n+4+4+4 by omega,atCar,atCar,atCar,ih]

private theorem finite {x : Row} {i n : Nat} {v : Word}
    (h : Paint x i (pack (line n v))) (j : Int) (l : 0≤j+12*↑n) :
    x (2*↑i+3+12*↑n+j)=field v j := by
  have p := h.2 ((j+12*↑n).toNat+2)
  rw [show (2:Int)*↑i+1+↑((j+12*↑n).toNat+2:Nat)=2*↑i+3+12*↑n+j by omega] at p
  rw [p,←atField v n j]
  change atBit (line n v) (j+12*↑n).toNat=_
  rw [field,if_neg (by omega)]

private theorem shiftRun {x y : Row} (t : Nat) (a i : Int)
    (h : ∀j : Int,i-↑t≤j → x (a+j)=y j) :
    Rule30.run x t (a+i)=Rule30.run y t i := by
  induction t generalizing i with
  | zero => exact h i (by omega)
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
      show a+i-1=a+(i-1) by omega,show a+i+1=a+(i+1) by omega,
      ih (i-1) (fun j l => h j (by omega)),ih i (fun j l => h j (by omega)),
      ih (i+1) (fun j l => h j (by omega))]

theorem onePass (v : Word) (i : Int) :
    Rule30.run (field v) 8 i=field (send v) (i+4) := by
  let n := (8-i).toNat
  have l : 8≤i+12*↑n := by unfold n;omega
  have s := started (pack (line (1+n) v))
  have p := orbit v 1 n
  have z := shiftRun (x:=seed (pack (line (1+n) v))) (y:=field v)
    8 (2*↑(0:Nat)+3+12*↑(1+n:Nat)) i (fun j k => finite s j (by omega))
  have g := finite p (i+4) (by omega)
  rw [←z,show (2:Int)*↑(0:Nat)+3+12*↑(1+n:Nat)+i=
    2*↑(4*1:Nat)+3+12*↑n+(i+4) by omega]
  exact g

theorem streaming (v : Word) (m : Nat) (i : Int) :
    Rule30.run (field v) (8*m) i=field (mail v m) (i+4*↑m) := by
  induction m generalizing v i with
  | zero => rw [show i+4*↑(0:Nat)=i by omega];rfl
  | succ m ih =>
    rw [show 8*(m+1)=8*m+8 by omega,run_add,mail]
    have g := shiftRun (x:=field (mail v m)) (y:=Rule30.run (field v) (8*m))
      8 (4*↑m) i (fun j _ => by rw [ih,Int.add_comm])
    rw [←g,onePass,show 4*↑m+i+4=i+4*↑(m+1:Nat) by omega]

end Rule30.WriteChain.Strip.Head.Train
