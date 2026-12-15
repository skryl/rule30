import Rule30.CompassBellApertureSevenWellLayout

namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag Token
open Scan (binary Digit Line bit tag lag)

variable (r : Nat) (p : Past) (t : Time) (x : Nat) (σ : Scheme)

theorem dataStep (i : Nat) :
    result σ t (line r p t x) (r+3+i)=writeCell t (updated t x) i := by
  let z := line r p t x
  have b : tag (lag z 1 (r+3+i))=decide (i=73) := by
    rw [lag,if_pos (by omega),show r+3+i-1=r+2+i by omega]
    unfold z
    rw [atData,info,(Scan.read _ _).2]
  have a : localRule (bit (lag z 2 (r+3+i))) (bit (lag z 1 (r+3+i))) (bit (z (r+3+i)))=
      (updated t x).testBit i := localBit _ _ _ _ _
  change cell _ _ (lag z 2 _) (lag z 1 _) (z _)=_
  simp only [cell,a,b,writeCell,raw]
  by_cases g : i=73
  · subst i
    have l : tag (lag z 2 (r+3+73))=false := by
      rw [lag,if_pos (by omega),show r+3+73-2=r+2+72 by omega]
      unfold z
      rw [atData,info,(Scan.read _ _).2];rfl
    have h : tag (z (r+3+73))=false := by
      unfold z
      rw [show r+3+73=r+2+74 by omega,atData,info,(Scan.read _ _).2];rfl
    simp [l,h]
  simp [g]

def Blank (n x : Nat) := ∀ i, n≤i+3 → x.testBit i=false

variable {n x : Nat}

theorem Blank.step (h : Blank n x) (l : 77≤n) (t : Time) :
    Blank (n+1) (updated t x) := by
  intro i u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [updated,tick_next,h j (by omega),h (j+1) (by omega),h (j+2) (by omega)]
  rfl

theorem Blank.endPhase (h : Blank n x) (l : 77≤n) {k : Nat} (u : r+2+n≤2^k) :
    lastPhase k (r+2+n) (line r p t x)=1 := by
  let z := line r p t x
  have a := (Scan.decode (k:=k) (i:=r+2+(n-1)) z (by omega)).1
  rw [show Scan.period k-1=Scan.period k-2+1 by have := Scan.positive k;omega,
    Scan.power,Scan.D,lag,if_pos (by omega),show r+2+(n-1)-1=r+2+(n-2) by omega] at a
  unfold z at a
  rw [atData,atData,info,info,h (n-1) (by omega),h (n-2) (by omega),
    decide_eq_false (show n-1≠73 by omega),decide_eq_false (show n-2≠73 by omega)] at a
  rw [lastPhase,show r+2+n=r+2+(n-1)+1 by omega,Scan.accum,a]
  rfl

end Rule30.Watched.Control.Seven.Edge.Well
