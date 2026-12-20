import Rule30.BobbinRelayRecPhysical

/-!
The first physical AND writes its contact on tick four. Assigning
that one contact v on a copy changes the initial state for every
subsequent block on the same schedule, with no horizon restriction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rec
open RingScan
set_option Elab.async false

theorem origin (a b : Bool) (f : Program) :
    run (signal a b f) 4 0=(a && b) := Shadow.Control.generated _ _ _

theorem initialCopy (a b : Bool) (f : Program) (v : Bool) :
    Active (passes (Shadow.Control.edit (input a b f) v) 4) f 0 v :=
  ⟨Shadow.Control.attached _ _ _ v ⟨4,by decide⟩,
    Shadow.Control.regains _ _ _ v⟩

theorem extracted (a b : Bool) (f : Program) (v : Bool) (j : Nat) :
    passes (Shadow.Control.edit (input a b f) v) (4+(j+1)) (site f j)=
      update f 0 v (j+1) := by
  have h := ((initialCopy a b f v).many j).writes
  rw [passes_add,passes,update]
  simpa only [Nat.zero_add] using h

theorem starts (f : Program) (j : Nat) : 4<time f j := by
  have h := inRange f (j+2)
  have a := Nat.lt_two_pow_self (n:=position f (j+2))
  unfold time width date;omega

theorem continuous (a b : Bool) (f : Program) (v : Bool) (j : Nat) :
    run (trial (signal a b f) 4 0 v) (time f j-4) (location f j)=
      update f 0 v (j+1) := by
  have eq : trial (signal a b f) 4 0 v=Shadow.Control.trial (input a b f) v := rfl
  have room := inRange f (j+2)
  have t := starts f j
  have h := observe (Shadow.Control.edit (input a b f) v) (width f j) (4+(j+1))
    (site f j) (by unfold width;omega) (Rec.room f j).2.1
  rw [atTime,Cascade.frame,Int.zero_add,Shadow.Control.translate,extracted,
    show date (width f j) (4+(j+1))=time f j-4 by unfold time date;omega,
    show ↑(time f j-4:Nat)-↑(site f j)+(4:Int)=location f j by unfold location;omega] at h
  rw [eq]
  exact h

def inverter : Program := fun _ => [(.xor,true)]

theorem toggles (v : Bool) (j : Nat) :
    update inverter 0 v (j+1)=(!update inverter 0 v j) := by
  rw [update]
  simp [inverter,compute,act,Shadow.Record.act]

theorem opposite (v : Bool) (j : Nat) :
    update inverter 0 (!v) j=(!update inverter 0 v j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [toggles,toggles,ih]

theorem sustained (a b : Bool) (j : Nat) :
    run (trial (signal a b inverter) 4 0 (!(a && b))) (time inverter j-4)
      (location inverter j)=
      (!run (signal a b inverter) (time inverter j) (location inverter j)) := by
  rw [continuous,raw,runBit,opposite]

theorem common :
    ∃ m p, 0<p ∧ Repeats (stock inverter 0) m p ∧
      ∀ a b : Bool,
        (∀ i≥m,signal a b inverter (-↑(30+i:Nat))=stock inverter 0 i) ∧
        ∀ i>0,signal a b inverter i=false := by
  have rep : ∀ i,inverter (0+1+i)=inverter (0+i) := fun _ => rfl
  obtain ⟨m,p,hp,r⟩ := ultimate (by decide : 0<1) rep
  refine ⟨m,p,hp,r,fun a b => ⟨?_,blank _⟩⟩
  intro i _
  rw [signal,input,row,if_neg (by omega),
    show (- -↑(30+i:Nat):Int).toNat=30+i by omega,Shadow.Control.body,
    if_neg (by omega),show 30+i-30=i by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rec
