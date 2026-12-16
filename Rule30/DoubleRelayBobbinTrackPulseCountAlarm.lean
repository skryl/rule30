import Rule30.DoubleRelayBobbinTrackPulseCountOrbit

/-! Three simultaneous zeros are equivalent to a missing retry.
The same event is also visible from five samples on site two alone. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair Stock detector column wake)
set_option Elab.async false

theorem sense (w : Stock) (x : Row) (f : Edits) (t : Nat) :
    Plan.mark (trace w x f) t ↔ trace w x f t 0=false ∧ Plan.Idle (trace w x f t) := by
  let X := trace w x f
  rw [Plan.mark,show t+2=t+1+1 by omega,lower w x f (t+1) 2 (by decide)]
  change X t 2=true ∧ X (t+1) 2=true ∧
    localRule (X (t+1) 1) (X (t+1) 2) (X (t+1) 3)=false ↔ _
  have l (i : Int) (r : i≤2) : X (t+1) i=step (X t) i := lower _ _ _ _ _ r
  rw [l 1 (by decide),l 2 (by decide)]
  change (X t 2=true ∧ localRule (X t 1) (X t 2) (X t 3)=true ∧
    localRule (localRule (X t 0) (X t 1) (X t 2))
      (localRule (X t 1) (X t 2) (X t 3)) (X (t+1) 3)=false ↔
    X t 0=false ∧ X t 1=false ∧ X t 2=true)
  generalize X t 0=a, X t 1=b, X t 2=c, X t 3=d, X (t+1) 3=e
  revert a b c d e
  decide +kernel

theorem lastLow (q : Pair) : pulse q 95 :=
  Or.inr ⟨87,Or.inr (Or.inr (Or.inr (Or.inr rfl))),rfl⟩

variable {x : Row} {w : Stock} {q : Pair} {n u : Nat}
variable (g : (plan w).Installed x) (f : Edits)
include g

theorem marks (t : Nat) : Plan.mark (trace w x f) t ↔
    ∃i p k,w i=some p ∧ pulse p k ∧ high p (f i) k=true ∧ t=start i+k := by
  rw [sense,receive g f,active]
  constructor
  · rintro ⟨⟨i,p,k,e,a,rfl⟩,_,y⟩
    exact ⟨i,p,k,e,a,(atLow g f e a).2.symm.trans y,rfl⟩
  rintro ⟨i,p,k,e,a,v,rfl⟩
  exact ⟨⟨_,_,_,e,a,rfl⟩,(atLow g f e a).1,(atLow g f e a).2.trans v⟩

theorem fired (t : Nat) : detector.fires (trace w x f t) ↔
    ∃i p,w i=some p ∧ t=start i+95 ∧ verdict (f i) p=true := by
  rw [Slot.cells,receive g f,active]
  constructor
  · rintro ⟨⟨i,p,k,l,a,rfl⟩,_,e⟩
    rw [(atLow g f l a).2,high,Bool.not_eq_false',Bool.and_eq_true,decide_eq_true_iff] at e
    exact ⟨i,p,l,by rw [e.1],e.2⟩
  rintro ⟨i,p,l,rfl,e⟩
  have h := atLow g f l (lastLow p)
  exact ⟨⟨_,_,_,l,lastLow p,rfl⟩,h.1,h.2.trans (by rw [high,e];rfl)⟩

theorem alone (s : Nat) : wake (column (trace w x f)) s ↔
    detector.fires (trace w x f (s+16)) := by
  rw [Slot.center,fired g f,marks g f]
  constructor
  · rintro ⟨b,⟨i,p,k,l,h,z,e⟩,v⟩
    rcases h with a|⟨j,a,rfl⟩
    · have o := (atLow g f l (u:=k+8) (Or.inr ⟨k,a,rfl⟩)).2
      rw [e,Nat.add_assoc,o,high,Bool.not_eq_false',Bool.and_eq_true,decide_eq_true_iff] at v
      exact ⟨i,p,l,by have := v.1;omega,v.2⟩
    have p₀ := small a
    rw [show s=start i+j by omega,(atLow g f l (u:=j) (Or.inl a)).2,high,
      decide_eq_false (by omega : j≠95)] at b
    contradiction
  rintro ⟨i,p,l,e,v⟩
  have k := (chart p (f i)).2.2.2.2.2.2 v
  have r := (window g f l 79 (by decide) 1 (by decide)).symm.trans k
  have o := (atLow g f l (lastLow p)).2
  rw [high,v] at o
  rw [show s=start i+79 by omega]
  exact ⟨r,⟨_,_,87,l,Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),rfl,rfl⟩,o⟩

theorem raw (t : Nat) : detector.fires (run x t) ↔
    ∃i,w i=some (true,true) ∧ t=start i+95 := by
  rw [←ordinary w x,fired g clean]
  constructor
  · rintro ⟨i,⟨a,b⟩,h,e,v⟩
    change (a && b)=true at v
    rw [Bool.and_eq_true] at v
    exact ⟨i,by rw [v.1,v.2] at h;exact h,e⟩
  rintro ⟨i,l,e⟩
  exact ⟨i,_,l,e,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
