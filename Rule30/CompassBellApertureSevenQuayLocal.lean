import Rule30.CompassBellApertureSevenQuayLayout

namespace Rule30.Watched.Control.Seven.Edge.Quay
variable {driver : Driver}
open Well (Time Token Tape datum parts cells copyTo Via)
open Scan (Line Digit binary bit tag lag)

variable (c : Track driver) (r : Nat) (p : Well.Past) (t x : Nat) (σ : Processor driver)

theorem localBit (i : Nat) :
    retired c r p t x (r+c.width+2+i)=(tick (c.pulse t) x).testBit i := by
  rw [retired,lag,lag,if_pos (by omega),if_pos (by omega),
    show r+c.width+2+i-1=r+c.width+1+i by omega,
    show r+c.width+2+i=r+c.width+1+(i+1) by omega,atData,atData,
    info,info,(Scan.read _ _).1,(Scan.read _ _).1]
  cases i with
  | zero =>
    rw [show r+c.width+1+(0+1)-2=r+c.width by omega,atClock,(Scan.read _ _).1,tick_zero]
  | succ i =>
    rw [show r+c.width+1+(i+1+1)-2=r+c.width+1+i by omega,atData,info,
      (Scan.read _ _).1,tick_next]

theorem dataStep (i : Nat) :
    Well.result σ (phase t) (line c r p t x) (r+c.width+2+i)=
      write (phase t) (tick (c.pulse t) x) i := by
  let z := line c r p t x
  have b : tag (lag z 1 (r+c.width+2+i))=decide (i=2) := by
    rw [lag,if_pos (by omega),show r+c.width+2+i-1=r+c.width+1+i by omega]
    unfold z
    rw [atData,info,(Scan.read _ _).2]
  have a : localRule (bit (lag z 2 (r+c.width+2+i))) (bit (lag z 1 (r+c.width+2+i)))
      (bit (z (r+c.width+2+i)))=(tick (c.pulse t) x).testBit i := localBit _ _ _ _ _ _
  change cell driver σ.gate (phase t) (lag z 2 _) (lag z 1 _) (z _)=_
  simp only [cell,a,b,write,info]
  by_cases g : i=2
  · subst i
    have l : tag (lag z 2 (r+c.width+2+2))=false := by
      rw [lag,if_pos (by omega),show r+c.width+2+2-2=r+c.width+1+1 by omega]
      unfold z
      rw [atData,info,(Scan.read _ _).2];rfl
    have h : tag (z (r+c.width+2+2))=false := by
      unfold z
      rw [show r+c.width+2+2=r+c.width+1+3 by omega,atData,info,(Scan.read _ _).2];rfl
    simp [l,h]
  simp [g]

variable {n x k : Nat}

theorem stepBlank (h : Well.Blank n x) (l : 6≤n) (b : Bool) :
    Well.Blank (n+1) (tick b x) := by
  intro i u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [tick_next,h j (by omega),h (j+1) (by omega),h (j+2) (by omega)]
  rfl

theorem endPhase (h : Well.Blank n x) (l : 6≤n) (u : r+c.width+1+n≤2^k) :
    Well.lastPhase k (r+c.width+1+n) (line c r p t x)=1 := by
  let z := line c r p t x
  have a := (Scan.decode (k:=k) (i:=r+c.width+1+(n-1)) z (by omega)).1
  rw [show Scan.period k-1=Scan.period k-2+1 by have := Scan.positive k;omega,
    Scan.power,Scan.D,lag,if_pos (by omega),
    show r+c.width+1+(n-1)-1=r+c.width+1+(n-2) by omega] at a
  unfold z at a
  rw [atData,atData,info,info,h (n-1) (by omega),h (n-2) (by omega),
    decide_eq_false (show n-1≠2 by omega),decide_eq_false (show n-2≠2 by omega)] at a
  rw [Well.lastPhase,show r+c.width+1+n=r+c.width+1+(n-1)+1 by omega,Scan.accum,a]
  rfl

end Rule30.Watched.Control.Seven.Edge.Quay
