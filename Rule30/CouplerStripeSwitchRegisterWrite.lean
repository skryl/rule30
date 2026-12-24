import Rule30.CouplerStripeSwitchRegisterEffect

/-! The comparison with idle is only in the proof. The memory
sees the actual packet by ordinary Rule 30 evolution throughout. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Arrival (Program)
variable {w n : Nat} {m : Row} {a : Program} {p : Bool × Bool}

theorem reverseIdle (z : 490≤time n) (i : Nat) (u : i≤84) :
    values (right (idle w m) (time n-i))=
      rollback (values (right (idle w m) (time n))) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rollback,←ih (by omega)]
    have h := quiet (w:=w) (m:=m) n z (83-i) (by omega)
    rw [show time n-84+(83-i)=time n-(i+1) by omega] at h
    rw [show time n-i=time n-(i+1)+1 by omega,step,h,cancel]

theorem Comes.actual (h : Comes a n p) (i : Nat) (u : i≤84) :
    values (right (load w m a) (time n-84+i))=
      forward p (values (right (idle w m) (time n))) i := by
  induction i with
  | zero =>
    rw [Nat.add_zero,h.same,reverseIdle h.bound _ (by decide)]
    rfl
  | succ i ih =>
    rw [←Nat.add_assoc,step,ih (by omega),h.controls i (by omega),forward]

theorem Comes.write (h : Comes a n p) (r s z : Bool)
    (v : values (right (idle w m) (time n))=(r,s,z)) :
    values (right (load w m a) (time n))=(r,s ^^ gate p r,z ^^ update p r s) ∧
    right (load w m a) (time n+1) 305=(z ^^ next p r s) := by
  have b := h.bound
  have c := h.actual (w:=w) (m:=m) 84 (by decide)
  rw [show time n-84+84=time n by omega,v,effect] at c
  refine ⟨c,?_⟩
  have d := congrArg Prod.snd c
  change (right (load w m a) (time n) 306,right (load w m a) (time n) 305)=
    (s ^^ gate p r,z ^^ update p r s) at d
  have e := congrArg Prod.fst c
  change right (load w m a) (time n) 307=r at e
  obtain ⟨f,g⟩ := Prod.mk.inj d
  rw [advance,show (305:Int)+1=306 by decide,show (305:Int)+2=307 by decide,
    f,g,e,consume]

end Rule30.WriteChain.Switch.Register
