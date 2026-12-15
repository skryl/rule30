import Rule30.HiddenTileSirenQuiet

/-! Inverting a single step costs at most 64 sites of additional
prefix. The synchronizing word 010 forces the western predecessor
bit independently of the eastern boundary. -/
namespace Rule30.HiddenTile.Siren
open Restart (under rewind ladder)
open Curtain.Stream (undo)

def Before (x : Row) (b : Int) (t : Nat) := ∀ i, i<b → x i=field t i

variable {x y : Row} {b j p : Int} {t d : Nat}

theorem bit (x : Row) (i : Int) :
    x (i-1)= (step x i ^^ (x i || x (i+1))) := by simp [step,localRule]

theorem sync (x : Row) (j : Int) (a : step x j=false) (b : step x (j+1)=true)
    (c : step x (j+2)=false) : x (j-1)=true := by
  rw [bit x j,a,show x j= (step x (j+1) ^^ (x (j+1) || x (j+2))) by
      simpa only [show j+1-1=j by omega,show j+1+1=j+2 by omega] using bit x (j+1),b,
    show x (j+1)= (step x (j+2) ^^ (x (j+2) || x (j+3))) by
      simpa only [show j+2-1=j+1 by omega,show j+2+1=j+3 by omega] using bit x (j+2),c]
  cases x (j+2) <;> cases x (j+3) <;> rfl

theorem earlier (a : Before (step x) b (t+1)) (h : b≤0) : Before x (b-64) t := by
  obtain ⟨p,l,r,z,u,v⟩ := witness (t+1) b h
  have y := sync x p ((a _ (by omega)).trans z) ((a _ (by omega)).trans u)
    ((a _ (by omega)).trans v)
  have e (i : Int) (hi : i<b) : step x i=step (field t) i :=
    (a _ hi).trans (moves _ _ (by omega))
  have w := sync (field t) p ((e _ (by omega)).symm.trans ((a _ (by omega)).trans z))
    ((e _ (by omega)).symm.trans ((a _ (by omega)).trans u))
    ((e _ (by omega)).symm.trans ((a _ (by omega)).trans v))
  have down (n : Nat) : x (p-1-↑n)=field t (p-1-↑n) ∧
      x (p-2-↑n)=field t (p-2-↑n) := by
    induction n with
    | zero =>
      simp only [Int.natCast_zero,Int.sub_zero]
      refine ⟨y.trans w.symm,?_⟩
      rw [show p-2=p-1-1 by omega,bit x,bit (field t),e _ (by omega),y,w]
      rfl
    | succ n ih =>
      rw [show p-1-↑(n+1)=p-2-↑n by omega,show p-2-↑(n+1)=p-2-↑n-1 by omega]
      refine ⟨ih.2,?_⟩
      rw [bit x,bit (field t),e _ (by omega),ih.2,show p-2-↑n+1=p-1-↑n by omega,ih.1]
  intro i hi
  have f := (down (p-1-i).toNat).1
  rwa [show p-1-↑(p-1-i).toNat=i by omega] at f

def later (c : Nat → Nat) := fun i => c (i+1)

theorem shift (c : Nat → Nat) (t d : Nat) (f : Nat → Bool) :
    rewind c (t+1) d f=rewind (later c) t d f := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [rewind,rewind,ih t.succ]
    rfl

theorem one (c : Nat → Nat) (y : Row) (j i : Int) (d : Nat) (hi : i+2<j-↑d) :
    step (under c j (d+1) y) i=under (later c) j d y i := by
  let f := fun r : Nat => y (j-↑r-1)
  let n := (j-↑d-i-3).toNat
  unfold step under
  rw [show (j-↑(d+1)-(i-1)-1).toNat=n+2 by unfold n;omega,
    show (j-↑(d+1)-i-1).toNat=n+1 by unfold n;omega,
    show (j-↑(d+1)-(i+1)-1).toNat=n by unfold n;omega,
    show (j-↑d-i-1).toNat=n+2 by unfold n;omega]
  simp only [rewind,shift]
  exact undo _ _ n

theorem rewindBefore (c : Nat → Nat) (h : b≤0) (r : b≤j) (a : Before y b (t+d)) :
    Before (under c j d y) (b-66*↑d) t := by
  induction d generalizing t c with
  | zero =>
    intro i hi
    rw [under,rewind,show j-↑(j-↑(0:Nat)-i-1).toNat-1=i by omega]
    exact a _ (by omega)
  | succ d ih =>
    rw [show t+(d+1)=t+1+d by omega] at a
    have f := ih (later c) a
    have z : Before (step (under c j (d+1) y)) (b-66*↑d-2) (t+1) := by
      intro i hi
      rw [one _ _ _ _ _ (by omega)]
      exact f _ (by omega)
    rw [show b-66*↑(d+1)=b-66*↑d-2-64 by omega]
    exact earlier z (by omega)

end Rule30.HiddenTile.Siren
