import Rule30.TagRelayApexSpoolCycle
import Rule30.TagRelayApexSpoolDelay

/-! The second high of the generated 0110 selects a fresh 0110.
The comparison restarts on the exact physical row at the later
decision, changing only the recorded bit. The future is ordinary
Rule 30, with no more changes ever. -/
namespace Rule30.TagRelay.Apex.Pin.Spool
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
variable {x : Row}

theorem trajectory (k n : Nat) :
    word 15 Serial.quiet (lap k+n)=tape (cursor n) (orbit n) := by
  rw [word,recurrence,(turning _ _).1,(turning _ _).2]

theorem packet (g : Prepared x 15) (k : Nat) (d : Fin 4) :
    let bit := (Tag.bits "0110")[d.val]?.getD false
    let r : Fin 7 := ⟨1+d.val,by omega⟩
    run x (Retry.tick (lap k+1)) 42512=true ∧
    size 2 (run x (541959*(lap k+2)+702))=5 ∧
    run x (541959*(lap k+2)+795) (dataSite 2 r)=bit ∧
    run x (Retry.tick (lap k+3+d.val)) 42512=bit := by
  have a (j : Nat) : run x (Retry.tick (lap k+j)) 42512=
      front (tape (cursor j) (orbit j)) := by
    rw [Retry.tick,sample g,←untouched g,trajectory]
  have u := plain g (lap k+2) ⟨1+d.val,by omega⟩
  rw [←untouched g,trajectory,(turning _ _).1] at u
  dsimp only
  rw [a 1,show lap k+3+d.val=lap k+(3+d.val) by omega,a]
  refine ⟨rfl,u.1,?_,?_⟩
  · exact u.2.trans ((by decide +kernel : ∀v : Fin 4,
      (tape (cursor 2) (orbit 2))[1+v.val]?.getD false=
        (Tag.bits "0110")[v.val]?.getD false) d)
  exact (by decide +kernel : ∀v : Fin 4,
    front (tape (cursor (3+v.val)) (orbit (3+v.val)))=
      (Tag.bits "0110")[v.val]?.getD false) d

/-- One physical slot at +795, subsequently sampled as the append
control. Its 0110 output extends the surviving 001 to seven bits. -/
theorem regenerated (g : Prepared x 15) (k : Nat) :
    run x (541959*(lap k+2)+795) (dataSite 2 3)=true ∧
    run x (loss k) 42512=true ∧
    line source (Tag.bits "010") (lap k+5)=Tag.bits "1001" ∧
    line source (Tag.bits "010") (lap k+6)=Tag.bits "0010110" := by
  have q := packet g k 2
  refine ⟨q.2.2.1,q.2.2.2,?_,?_⟩
  · rw [←first,←untouched g,trajectory]
    rfl
  rw [←first,←untouched g,trajectory]
  rfl

def suppress (x : Row) (k : Nat) := replace (run x (loss k)) false

theorem single (g : Prepared x 15) (k : Nat) (j : Int) :
    suppress x k j≠run x (loss k) j ↔ j=42512 := by
  by_cases a : j=42512
  · subst j
    simp [suppress,replace,(regenerated g k).2.1]
  simp [suppress,replace,a]

theorem restarted (x : Row) (k t : Nat) :
    Lamp.trace x (erase k) (loss k+t)=run (suppress x k) t := by
  have z : ∀n,loss k<Retry.tick n → erase k n=none := by
    intro n h
    exact if_neg (by unfold loss Retry.tick at h;omega)
  have a : Serial.frame x (erase k) (lap k+5)=run x (541959*(lap k+5)) := by
    rw [←Serial.raw]
    exact Lamp.Imprint.agree _ _ _ _ fun n l => if_neg (by omega)
  rw [Lamp.later _ _ _ z,loss,←Nat.add_zero (Retry.tick (lap k+5)),
    Lamp.suffix _ _ _ _ (by decide),run,a,Serial.applyAt,erase,if_pos rfl]
  change run (write (run x _) false) t=_
  rw [write,←run_add]
  rfl

theorem short (g : Prepared x 15) (k : Nat) :
    tape 2 (read (run (suppress x k) 101928))=Tag.bits "001" ∧
    tape 2 (read (run (run x (loss k)) 101928))=Tag.bits "0010110" := by
  have a := changed g k
  rw [inspect,inspect,(turning _ _).1,Serial.raw] at a
  rw [←restarted,←run_add,show loss k+101928=541959*(lap k+6)+0 by
    unfold loss Retry.tick;omega,Lamp.before _ _ _ _ (by decide),run]
  exact ⟨a.2,a.1⟩

theorem halt (g : Prepared x 15) (k t : Nat) :
    Stamp.detector.fires (run (suppress x k) t) ↔ ∃j,t=3895641+541959*j := by
  rw [←restarted,first_empty g]
  unfold loss Retry.tick
  constructor
  · rintro ⟨n,h,p⟩
    exact ⟨n-(lap k+13),by omega⟩
  rintro ⟨j,rfl⟩
  exact ⟨lap k+13+j,by omega,by omega⟩

end Rule30.TagRelay.Apex.Pin.Spool
