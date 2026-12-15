import Rule30.CompassBellApertureSevenMargin

namespace Rule30.Watched.Control.Seven.Edge
open FeedRail

def literalA (n : Nat) : Int := 15*n+1037
def literalB (n : Nat) : Int := 15*n+1052

theorem panel (n : Nat) (a b : Bool) :
    launched n a b =
      let s := if a then flip (wall 0) (literalA n) else wall 0
      if b then flip s (literalB n) else s := by
  cases a <;> cases b
  · rfl
  · simp only [launched,if_true,Bool.false_eq_true,if_false,dot]
    rw [show (15*↑(n+70:Nat)+2:Int)=literalB n by unfold literalB;omega]
  · simp only [launched,if_true,Bool.false_eq_true,if_false,dot]
    rw [show (15*↑(n+69:Nat)+2:Int)=literalA n by unfold literalA;omega]
  funext i
  simp only [launched,if_true,shift,adjacent,dot,flip,wall]
  rw [show (i-↑(15*(n+47):Nat))%15=i%15 by omega]
  simp only [show i-↑(15*(n+47):Nat)=347 ↔ i=literalB n by unfold literalB;omega,
    show i-↑(15*(n+47):Nat)=15*↑(22:Nat)+2 ↔ i=literalA n by unfold literalA;omega]

theorem standard (n : Nat) (a b : Bool) : Stable (launched n a b) := by
  intro i l
  rw [panel]
  have p : i≠literalA n := by unfold literalA;omega
  have q : i≠literalB n := by unfold literalB;omega
  cases a <;> cases b <;> simp [flip,p,q]

def widthAt (a b : Bool) : Nat := if a=b then 64 else if a then 32 else 47
def wordAt (a b : Bool) : Nat :=
  if a=b then train 5 0 else if a then 0x77c657c1 else extend 0x77c657c1

def Prefix (s : Row) (m x : Nat) := ∀ i : Nat,i<m → s (1+↑i)=x.testBit i

theorem wallWord : Prefix (wall 0) 64 (train 5 0) := by
  intro i l
  have a := congrFun (shiftTrain 5 0) (1+↑i)
  rw [row,right,shift,row,left _ _ (by omega),wall,
    show (1+↑i-↑(15*5:Nat))%15=(1+↑i:Int)%15 by omega] at a
  exact a.symm

theorem Crossing.word {s : Row} {t q : Nat} (h : Crossing s t q) :
    Prefix (run s t) (32+15*q) (train q 0x77c657c1) := by
  obtain ⟨x,u,g⟩ := h.front
  have k : fleet.all (fun y => y%2^32==0x77c657c1)=true := by decide +kernel
  have z := beq_iff_eq.mp (List.all_eq_true.mp k _ u)
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ (2^38:Nat))] at z
  have e (j : Nat) : train j x%2^(32+15*j)=train j 0x77c657c1 := by
    induction j with
    | zero => exact z
    | succ j ih =>
      rw [train,train,show 32+15*(j+1)=32+15*j+15 by omega]
      exact Motion.combine ih 15 brick
  intro i l
  rw [g _ (by omega),row,right,Match.same (e q) i l]

theorem equalWord (n : Nat) :
    Prefix (run (launched n true true) (readTime n)) 64 (train 5 0) := by
  obtain ⟨z,_,h⟩ := (doubleRun n).front
  rw [shiftTrain] at h
  have a (i : Int) (l : i≤↑(705:Nat)) :
      run (launched n true true) (5880+70*n) i=wall 0 i := by
    rw [h _ (by omega),shift,row,left _ _ (by omega),wall,wall]
    congr 2
    omega
  intro i l
  rw [show readTime n=5880+70*n+21 by unfold readTime;omega,run_add,
    cone a _ _ (by omega),ether,←wallWord _ l]
  rfl

theorem assembled (n : Nat) (a b : Bool) :
    (∀ i<readTime n,¬alarm.fires (run (launched n a b) i)) ∧
    Prefix (run (launched n a b) (readTime n)) (widthAt a b) (wordAt a b) := by
  cases a <;> cases b
  · refine ⟨fun i _ u => silent ⟨i,u⟩,?_⟩
    change Prefix (run (wall 0) _) 64 (train 5 0)
    rw [ether,show wall (readTime n)=wall 0 by
      funext i;rw [wall,wall,show readTime n%7=0 by unfold readTime;omega]]
    exact wallWord
  · exact ⟨(runner n).quiet,(runner n).word⟩
  · exact ⟨(winner n).quiet,(winner n).word⟩
  have r := transmit (s:=adjacent) (k:=840)
    (by intro i h;rw [adjacent,dot,flip,if_neg (by omega),flip,if_neg (by omega)])
    adjCheck (n+47)
  exact ⟨fun i l => r.2 i (by unfold readTime at l;omega),equalWord n⟩

theorem generated (n : Nat) (a b : Bool) :
    run (launched n a b) (readTime n) 17=decide (a=b) := by
  have h := (assembled n a b).2 16 (by unfold widthAt;split <;> first | decide | split <;> decide)
  exact h.trans (by cases a <;> cases b <;> decide +kernel)

end Rule30.Watched.Control.Seven.Edge
