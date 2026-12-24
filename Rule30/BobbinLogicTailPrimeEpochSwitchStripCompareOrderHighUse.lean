import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighDrive

/-! Both values of the target occur on arbitrarily late visits of
the selected control phase, on every one of the programmed rows. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
open Carrier (ray)

def atCycle (cs : List Cell) (q s : Bool) (m : Nat) :=
  sample (ray (Latch.row cs q s) (Latch.launch cs+5*m)) (Latch.place cs+2*↑m)

def inc (u : Triple) : Triple :=
  let (a,b,c) := u
  (!a,b ^^ a,c ^^ (a && b))

theorem successive (cs : List Cell) (q s : Bool) (m : Nat) (l : 115≤m) :
    atCycle cs q s (m+1)=inc (atCycle cs q s m) := by
  have g := (live cs q s m l).2.1
  rw [atCycle,Nat.mul_succ,←Nat.add_assoc,
    show Latch.place cs+2*↑(m+1:Nat)=Latch.place cs+2*↑m+2 by omega]
  exact g

theorem half (cs : List Cell) (q s : Bool) (m : Nat) (l : 115≤m) :
    let u := atCycle cs q s m
    atCycle cs q s (m+4)=(u.1,u.2.1,!u.2.2) := by
  have law (u : Triple) : inc (inc (inc (inc u)))=(u.1,u.2.1,!u.2.2) := by
    rcases u with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> rfl
  have a := successive cs q s m l
  have b := successive cs q s (m+1) (by omega)
  have c := successive cs q s (m+2) (by omega)
  have d := successive cs q s (m+3) (by omega)
  rw [c,b,a,law] at d
  exact d

theorem selected (a b c d : Nat) (s : Bool) (n : Nat) :
    let v := atCycle (Latch.tests a b c d) false s
    let m := 116+4*n
    (v (m+1)).2.2=((v m).2.2 ^^ ((decide (a≤b) && decide (d<c)) && s)) := by
  dsimp only
  rw [atCycle,Nat.mul_succ,←Nat.add_assoc,
    show Latch.place (Latch.tests a b c d)+2*↑(116+4*n+1:Nat)=
      Latch.place (Latch.tests a b c d)+2*↑(116+4*n:Nat)+2 by omega]
  exact control a b c d s n

theorem either (a b c d : Nat) (s r : Bool) (n : Nat) :
    let v := atCycle (Latch.tests a b c d) false s
    ∃k : Nat,n≤k ∧ k≤n+1 ∧ (v (116+4*k)).2.2=r ∧
      (v (116+4*k+1)).2.2=(r ^^ ((decide (a≤b) && decide (d<c)) && s)) := by
  let cs := Latch.tests a b c d
  let v := atCycle cs false s
  by_cases g : (v (116+4*n)).2.2=r
  · refine ⟨n,by omega,by omega,g,?_⟩
    rw [←g]
    exact selected a b c d s n
  have v1 : (v (116+4*(n+1))).2.2=r := by
    unfold v
    rw [Nat.mul_succ,←Nat.add_assoc,half _ _ _ _ (by omega)]
    exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ g
  refine ⟨n+1,by omega,by omega,v1,?_⟩
  rw [←v1]
  exact selected a b c d s (n+1)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
