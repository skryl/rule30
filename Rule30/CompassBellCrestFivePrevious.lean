import Rule30.CompassBellCrestFiveField

namespace Rule30.HiddenTile.Difference.Pivot.Five.Tail

def Before (x : Row) (j b : Int) := ∀i<b,x i=field j i

variable {x : Row} {j b : Int} {t : Nat}

theorem earlier (a : Before (step x) (j-3766) b) : Before x j (b-130) := by
  obtain ⟨p,l,r,z,u,v⟩ := gap (j-3766) b
  have y := Siren.sync x p ((a _ (by omega)).trans z) ((a _ (by omega)).trans u)
    ((a _ (by omega)).trans v)
  have e (i : Int) (hi : i<b) : step x i=step (field j) i :=
    (a _ hi).trans (by rw [maps])
  have w := Siren.sync (field j) p ((e _ (by omega)).symm.trans ((a _ (by omega)).trans z))
    ((e _ (by omega)).symm.trans ((a _ (by omega)).trans u))
    ((e _ (by omega)).symm.trans ((a _ (by omega)).trans v))
  have down (n : Nat) : x (p-1-↑n)=field j (p-1-↑n) ∧
      x (p-2-↑n)=field j (p-2-↑n) := by
    induction n with
    | zero =>
      simp only [Int.natCast_zero,Int.sub_zero]
      refine ⟨y.trans w.symm,?_⟩
      rw [show p-2=p-1-1 by omega,Siren.bit x,Siren.bit (field j),e _ (by omega),y,w]
      rfl
    | succ n ih =>
      rw [show p-1-↑(n+1)=p-2-↑n by omega,show p-2-↑(n+1)=p-2-↑n-1 by omega]
      refine ⟨ih.2,?_⟩
      rw [Siren.bit x,Siren.bit (field j),e _ (by omega),ih.2,show p-2-↑n+1=p-1-↑n by omega,ih.1]
  intro i hi
  have f := (down (p-1-i).toNat).1
  rwa [show p-1-↑(p-1-i).toNat=i by omega] at f

theorem prior (h : Before (run x t) (j-3766*↑t) b) : Before x j (b-130*↑t) := by
  induction t generalizing b with
  | zero => simpa only [run,Int.natCast_zero,Int.mul_zero,Int.sub_zero] using h
  | succ t ih =>
    rw [run,show j-3766*↑(t+1)=j-3766*↑t-3766 by omega] at h
    rw [show b-130*↑(t+1)=b-130-130*↑t by omega]
    exact ih (earlier h)

theorem back (h : Before (run x 13) j b) : Before x (j+6) (b-1690) := by
  apply prior (t:=13)
  intro i hi
  rw [h _ hi,field,field,
    show (i-(j+6-3766*↑(13:Nat)))%12238=(i-j)%12238 by omega]

set_option exponentiation.threshold 12300 in
theorem blank : Before (Stock.seed false .a) (-13288) (-13288) := by
  intro i hi
  rw [Stock.left _ _ _ hi,field,period,Nat.testBit_mod_two_pow,decide_eq_true (by omega),
    Bool.true_and,show 12237-((-13288-i-1).toNat%12238)=((i- -13288)%12238).toNat by omega]

end Rule30.HiddenTile.Difference.Pivot.Five.Tail
