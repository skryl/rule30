import Rule30.QuickStopCadenceCode

/-! After a fixed startup of three ticks, site 3 selects a raw
head and governs the contact spacing. This schedule can be checked
from the local rhythm without keeping a command counter. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Cfg Word before ended)

def stateAt (w : Word) (j : Nat) := iterateSource CTS.next (start w) j
def contact (w : Word) (j : Nat) := run (encoding.row w) (atTime j)

variable {w : Word} {j : Nat}

theorem locate (l : w.length≤5) (p : before (start w) j) :
    contact w j=port (stateAt w j) (run (encoding.row w) (22*j)) ∧
    phase (stateAt w j)=decide (j%2=1) := by
  have h := (load w l).phaseAt p
  change phase (stateAt w j)=(false ^^ decide (j%2=1)) at h
  rw [Bool.false_xor] at h
  exact ⟨by rw [contact,atTime,run_add,port,h],h⟩

theorem inspect (l : w.length≤5) (p : before (start w) j) :
    tape (contact w j)=(stateAt w j).tape ∧
    (empty (contact w j)=true ↔ CTS.halted (stateAt w j)) ∧
    contact w j 3=decide (j%2=1) := by
  obtain ⟨h,m⟩ := locate l p
  have r := (load w l).visit p
  rw [h]
  exact ⟨r.reconstruct,r.empty,(pace r.warm _).trans m⟩

theorem progress (l : w.length≤5) (p : before (start w) (j+1)) :
    head (contact w j)=(stateAt w j).tape.headD false ∧
    append (contact w j)=Triplet.writing (stateAt w j) ∧
    next (contact w j)=contact w (j+1) ∧
    tape (contact w (j+1))=(tape (contact w j)).tail ++
      if append (contact w j) then [false,true] else [] := by
  have a : before (start w) j := fun i e => p i (by omega)
  have d := p j (by omega)
  have r := (load w l).visit a
  have u := r.arrive d
  have q : next (contact w j)=contact w (j+1) := by
    rw [next,(inspect l a).2.2,contact,contact,←run_add,atTime,atTime]
    by_cases b : j%2=1
    · rw [decide_eq_true b,decide_eq_false (by omega : ¬(j+1)%2=1)]
      apply congrArg
      simp [offset,delayToNext]
      omega
    rw [decide_eq_false b,decide_eq_true (by omega : (j+1)%2=1)]
    apply congrArg
    simp [offset,delayToNext]
    omega
  refine ⟨?_,?_,q,?_⟩
  · rw [(locate l a).1]
    exact u.1
  · rw [(locate l a).1]
    exact u.2.1
  rw [←q,(locate l a).1]
  exact r.update d

theorem synchronization (l : w.length≤5) (p : before (start w) (j+1)) :
    (contact w j 3=decide (j%2=1)) ∧
    (if contact w j 3 then contact w j 30 else contact w j 31)=
      (stateAt w j).tape.headD false ∧
    (contact w j 3 && contact w j 30)=Triplet.writing (stateAt w j) ∧
    run (contact w j) (if contact w j 3 then 17 else 27)=contact w (j+1) := by
  have g := progress l p
  have a : before (start w) j := fun i e => p i (by omega)
  exact ⟨(inspect l a).2.2,g.1,g.2.1,g.2.2.1⟩

end Rule30.Quick.Stop.Free.Port.Cadence
