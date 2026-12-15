import Rule30.DoubleRelayContactEdit

/-!
Physical single-cell edits to the live Y register retain the
countdown and the timing of the stationary contact alarm. They
alter the final value and every intervening Y after the write.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
open Ruler

def location (r : Nat) (d : Bool) := site d+34-512*↑(r+1:Nat)
def switchRow (x : Row) (r : Nat) (d : Bool) :=
  Recurrent.toggle (run (place x (r+1)) 34) (location r d)

variable {x : Row} {r y m k : Nat}

theorem physical (x : Row) (r : Nat) (d : Bool) :
    run (switchRow x r d) 478=place (later x d) r := by
  have e : switchRow x r d=fun j => fault x d (j-(34-512*↑(r+1:Nat))) := by
    funext j
    unfold switchRow fault Recurrent.toggle location write
    rw [beforePlace,show j-(34-512*↑(r+1:Nat))=j+512*↑(r+1:Nat)-↑(34:Nat) by omega]
    simp only [show j=site d+34-512*↑(r+1:Nat) ↔ j+512*↑(r+1:Nat)-↑(34:Nat)=site d by omega]
  funext j
  rw [e,Recurrent.translate,place,later,frame]
  congr 1;omega

theorem Ready.early (h : Ready x (r+1) m y) (d : Bool) (t : Nat) (lt : t<478) :
    ¬alarm.fires (run (switchRow x r d) t) := by
  intro v
  apply h.silent (34+t) (by omega)
  intro i
  rw [run_add]
  have e : run (run (place x (r+1)) 34) t (alarm.start+i.val)=
      run (switchRow x r d) t (alarm.start+i.val) := by
    apply light_cone
    intro j lo _
    rw [switchRow,Recurrent.toggle,if_neg (by
      rw [show alarm.start=17 by rfl] at lo
      unfold location site;split <;> omega)]
  exact e.trans (v _)

theorem Ready.station (h : Ready x (r+1) m y) (d : Bool) :
    alarm.fires (run (switchRow x r d) (478+(512*r+2))) ∧
    ∀ t<478+(512*r+2), ¬alarm.fires (run (switchRow x r d) t) := by
  obtain ⟨a,b⟩ := (h.fault d).first
  constructor
  · rw [run_add,physical]
    exact a
  intro t ht
  by_cases e : t<478
  · exact h.early d t e
  rw [show t=478+(t-478) by omega,run_add,physical]
  exact b _ (by omega)

theorem Ready.future (h : Ready x (r+1) m y) (d : Bool) (i : Nat) (le : i≤r)
    (ok : bound (r+1) m≤k) :
    let z := other m y d+1+i
    z≠y+(1+i) ∧
    inspect (run (switchRow x r d) (478+512*i)) k=test (r-i) z ∧
    inspect (run (switchRow x r d) (478+(512*i+2))) k=exit (r-i) z := by
  have e : other m y d≠y := different true (2*m) y d
  rw [run_add,run_add (switchRow x r d) 478,physical]
  refine ⟨by omega,?_⟩
  exact (h.fault d).trace i le (by unfold bound at *;omega)

theorem Ready.sumEdited (h : Ready x (r+1) m y) (d : Bool)
    (ok : bound (r+1) m≤k) :
    let z := inspect (run (switchRow x r d) (478+(512*r+2))) k
    z.pc=.halt ∧ z.x=0 ∧ z.y=other m y d+1+r ∧ z.y≠y+(r+1) := by
  obtain ⟨u,_,v⟩ := h.future d r (Nat.le_refl _) ok
  rw [v,Nat.sub_self]
  exact ⟨rfl,rfl,rfl,by rw [Nat.add_comm r];exact u⟩

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
