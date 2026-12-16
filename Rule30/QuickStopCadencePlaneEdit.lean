import Rule30.QuickStopCadencePlaneResult

/-! Four single-site diagnostics. Turning on the first write produces a recurring pair and prevents the alarm forever. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Plane

open Triplet (Word Cfg before)

def original (a c : Bool) := board a false c false
def altered (a c : Bool) := Triplet.flip (run (original a c) 30) 30
def after (a c : Bool) := run (altered a c) 14
def orbit (a c : Bool) (t : Nat) :=
  if t<30 then run (original a c) t else run (altered a c) (t-30)

theorem single (a c : Bool) (i : Int) :
    altered a c i≠run (original a c) 30 i ↔ i=30 := Triplet.unique _ _ _

def first (a c : Bool) := advance (advance (bits a false c false))

theorem atThirty (a c : Bool) :
    altered a c=Independent.changed (seedRow (first a c)) := by
  have g : Triplet.check (bits a false c false)=true ∧
      Triplet.check (advance (bits a false c false))=true := by
    cases a <;> cases c <;> decide +kernel
  rw [altered,original,board,show 30=11+(11+8) by decide,run_add,Triplet.replay g.1,
    run_add,Triplet.replay g.2]
  rfl

theorem rejoin (a c : Bool) :
    Rel 4 (stateAt (controls true false) 2) (after a c) := by
  have p : Primed (seedRow (first a c)) := Port.init (by cases a <;> cases c <;> decide +kernel)
  have q : Triplet.check (Independent.push (first a c) 3)=true := by cases a <;> cases c <;> decide +kernel
  rw [after,atThirty,show 14=3+11 by decide,run_add,Independent.restore p,Triplet.replay q]
  apply sound (i:=4)
  cases a <;> cases c <;> decide +kernel

theorem ongoing :
    ¬Halts CTS.next CTS.halted (stateAt (controls true false) 2) := by
  rintro ⟨j,h⟩
  exact never (Or.inl rfl) true true (d:=false) ⟨j+2,h⟩

theorem clock (a c : Bool) (t : Nat) : orbit a c t 3=idle t := by
  rw [orbit]
  split
  · exact (finish a c).1 t (by omega)
  by_cases s : t<44
  · have h : run (altered a c) (t-30) 3=run (original a c) t 3 := by
      conv => rhs;rw [show t=30+(t-30) by omega,run_add]
      apply light_cone
      intro i _ l
      rw [altered,Triplet.flip,if_neg (by omega)]
    rw [h]
    exact (finish a c).1 t (by omega)
  have v := ((rejoin a c).forever ongoing).1 (t-44)
  rw [after,←run_add,show 14+(t-44)=t-30 by omega,idle,
    show (t-44)%11=t%11 by omega] at v
  exact v

theorem blocks (a c : Bool) (t : Nat) : ¬Tandem.alarm (orbit a c) t :=
  Tandem.quiet (fun i _ => clock a c i)

theorem third (a c : Bool) : run (after a c) 3 84=c := by
  rw [after,←run_add]
  have e : run (altered a c) 17 84=run (original a c) 47 84 := by
    rw [show 47=30+17 by decide,run_add]
    apply light_cone
    intro i l _
    rw [altered,Triplet.flip,if_neg (by omega)]
  exact e.trans (data _ _ _ _).2

end Rule30.Quick.Stop.Free.Port.Cadence.Plane
