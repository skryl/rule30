import Rule30.QuickDispatch

/-!
The two computed values are at adjacent physical sites when their
joint command is first detected. The following register update and
the exact next instruction time follow from the ordinary orbit.
-/
namespace Rule30.Quick.Dispatch
open Return (Safe resume start)
open Pace (input firstBit secondBit)

variable {x : Nat}

theorem timed (r : Safe x) (t : Nat) (p q : Bool) :
    (label p q).fires (run (start x) t) ↔
      ∃ i, t=5+8*i ∧ tagged (word (resume x) i)=true ∧
        firstBit (word (resume x) i)=p ∧ secondBit (word (resume x) i)=q := by
  have hit (i : Nat) : run (start x) (5+8*i)=input (word (resume x) i) := by
    rw [show 5+8*i=4+(8*i+1) by omega,run_add,r.entry.1,run_add,r.2.round];rfl
  constructor
  · intro f
    have e := ((Issue.fires p q _).mp ((fires p q _).mp f).1).1.1
    have l : 4≤t := by
      by_cases k : 4≤t
      · exact k
      have h := ((Pace.fromCapture r rfl).2.2.1 t
        (by have := (Pace.positive (enable (resume x))).1;omega)).mp e
      have := (Pace.positive (enable (resume x))).1
      omega
    have a := e
    rw [show t=4+(t-4) by omega,run_add,r.entry.1,Pace.timing r.2] at a
    obtain ⟨i,rfl⟩ : ∃ i, t=5+8*i := ⟨(t-4)/8,by omega⟩
    rw [hit,recognize (r.2.stable _)] at f
    exact ⟨i,rfl,f⟩
  rintro ⟨i,rfl,h⟩
  rw [hit,recognize (r.2.stable _)]
  exact h

def Choice (u : Row) (p q : Bool) (t : Nat) :=
  (label p q).fires (run u t) ∧
  (∀ i<t, ∀ a b, ¬(label a b).fires (run u i)) ∧
  run u t 3=p ∧ run u t 4=q ∧ run u t 6=(p ^^ q) ∧
  (gate (nand p q)).fires (run u (t+6)) ∧
  run u (t+7) 1=nand p q ∧ run u (t+7) 2=nand p q ∧
  (∀ d, 0<d → d≤Pace.gap (nand p q) →
    (Pace.clocked.fires (run u (t+d)) ↔ d=Pace.gap (nand p q))) ∧
  ∃ y, Pace.Active y ∧ run u (t+Pace.gap (nand p q))=input y

theorem select (r : Safe x) {p q : Bool} (h : verify p q (resume x) 15=true) :
    ∃ t, 5≤t ∧ t≤117 ∧ Choice (start x) p q t := by
  obtain ⟨i,l,s,b,c,no⟩ := sound h
  have hit : (label p q).fires (run (start x) (5+8*i)) :=
    (timed r _ _ _).mpr ⟨i,rfl,s,b,c⟩
  obtain ⟨m,e,_⟩ := (fires _ _ _).mp hit
  obtain ⟨_,_,u,v⟩ := (Issue.fires _ _ _).mp m
  refine ⟨5+8*i,by omega,by omega,hit,?_,u,v,e,?_⟩
  · intro t lt j k f
    obtain ⟨n,d,a,_⟩ := (timed r _ _ _).mp f
    exact Bool.noConfusion ((no n (by omega)).symm.trans a)
  have a := issue (r.2.stable i) s
  let y := word (resume x) i
  have eq : run (start x) (5+8*i)=input y := by
    rw [show 5+8*i=4+(8*i+1) by omega,run_add,r.entry.1,run_add,r.2.round];rfl
  obtain ⟨_,_,f,g,k,z⟩ := Pace.computes a
  have ans : Pace.answer (input y)=nand p q := by rw [←eq,Pace.answer,u,v]
  change Pace.answer (input (word (resume x) i))=nand p q at ans
  rw [ans] at f g k z
  rw [run_add,run_add _ _ 7,eq]
  refine ⟨f,g,k,?_,Pace.advance y,(Pace.reset a).1,?_⟩
  · intro d lo hi
    rw [run_add,eq]
    exact z d lo hi
  have eq2 : Pace.result y=nand p q := by rw [Pace.result,b,c]
  rw [run_add,eq,←eq2]
  exact (Pace.reset a).2

end Rule30.Quick.Dispatch
