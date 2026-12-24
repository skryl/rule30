import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainWind
import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainRoute

/-! On one fixed pair of exteriors a bit written by the moving
register selects which cell receives a one at the next pass.
The pair is read back one tick later. -/
namespace Rule30.WriteChain.Strip.Head.Train

def system (e d : Bool) (v : Word) := field (register e d++v)

def placeAt (m : Nat) : Int := -(4*↑m)

theorem state (e d : Bool) (v : Word) (m j : Nat) :
    Rule30.run (system e d v) (8*m) (placeAt m+↑j)=
      atBit (register e (result e d m)++store e d v m) j := by
  rw [system,streaming,runningStore,show placeAt m+↑j+4*↑m=↑j by unfold placeAt;omega,
    field,if_neg (by omega),show (↑j:Int).toNat=j by omega]

private theorem decode {x : Row} {i : Int} {e d b : Bool} {v : Word}
    (a : b=d) (s : atBit v 0=(e && d)) (t : atBit v 1=(!e && d))
    (q : ∀j : Nat,x (i+↑j)=atBit (register e (d ^^ e)++v) j) :
    b=d ∧ x (i+9)=(b ^^ e) ∧ x (i+10)=true ∧
      x (i+11)=(e && b) ∧ x (i+12)=(!e && b) := by
  subst b
  exact ⟨rfl,q 9,q 10,(q 11).trans s,(q 12).trans t⟩

theorem feed (e d : Bool) (v : Word) (m : Nat) :
    let x := system e d v
    let b := Rule30.run x (8*m) (placeAt m+9)
    let y := Rule30.run x (8*(m+1))
    let j := placeAt (m+1)
    b=result e d m ∧ y (j+9)=(b ^^ e) ∧ y (j+10)=true ∧
      y (j+11)=(e && b) ∧ y (j+12)=(!e && b) := by
  have a : Rule30.run (system e d v) (8*m) (placeAt m+9)=result e d m := state e d v m 9
  have k := state e d v (m+1)
  simp only [result,store] at k
  have h := (puts e (result e d m) (store e d v m)).2
  exact decode (x:=Rule30.run (system e d v) (8*(m+1))) (i:=placeAt (m+1))
    (e:=e) (v:=tail e (result e d m) (store e d v m)) a h.1 h.2 k

private theorem collect {x : Row} {e d : Bool} {j : Int}
    (l : x (j+10)=true) (a : x (j+11)=(e && d)) (b : x (j+12)=(!e && d)) :
    Rule30.step x (j+11)=(!d) := by
  rw [Rule30.step,show j+11-1=j+10 by omega,show j+11+1=j+12 by omega,l,a,b]
  cases e <;> cases d <;> rfl

theorem readback (e d : Bool) (v : Word) (m : Nat) :
    Rule30.run (system e d v) (8*(m+1)+1) (placeAt (m+1)+11)=
      (!Rule30.run (system e d v) (8*m) (placeAt m+9)) := by
  obtain ⟨_,_,l,a,b⟩ := feed e d v m
  rw [Rule30.run]
  exact collect (x:=Rule30.run (system e d v) (8*(m+1))) (j:=placeAt (m+1)) (e:=e) l a b

theorem physicalStore (e d : Bool) (v : Word) (m j : Nat) :
    Rule30.run (system e d v) (8*m) (placeAt m+11+↑j)=atBit (store e d v m) j := by
  rw [show placeAt m+11+↑j=placeAt m+↑(j+11:Nat) by omega,state]
  rfl

theorem distinctStore (e d : Bool) (v w : Word) (m : Nat)
    (l : v.length=w.length)
    (h : ∀j : Nat,j<v.length+12*m →
      Rule30.run (system e d v) (8*m) (placeAt m+11+↑j)=
      Rule30.run (system e d w) (8*m) (placeAt m+11+↑j)) : v=w := by
  apply retains e d v w m
  have a : (store e d v m).length=(store e d w m).length := by rw [space,space,l]
  have b (j : Nat) (u : j<(store e d v m).length) :
      atBit (store e d v m) j=atBit (store e d w m) j := by
    rw [←physicalStore,←physicalStore]
    exact h j (by rwa [space] at u)
  exact equalBits a b
  where
    equalBits {x y : Word} (p : x.length=y.length)
        (q : ∀j,j<x.length → atBit x j=atBit y j) : x=y := by
      induction x generalizing y with
      | nil => cases y <;> simp_all
      | cons a x ih =>
        cases y with
        | nil => simp at p
        | cons b y =>
          have r : a=b := q 0 (by simp)
          rw [r,ih (by simpa using p) (fun i k => q (i+1) (by simpa using k))]

end Rule30.WriteChain.Strip.Head.Train
