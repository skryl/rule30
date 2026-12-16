import Rule30.TrackPointerRange

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {P : CTS.Program} {u : Word} (h : u≠[]) {s : Nat} {q : State P} {c : CTS.Config P}

def Running (c : CTS.Config P) := ¬Halts CTS.next CTS.halted c

theorem Running.live (g : Running c) : ¬CTS.halted c :=
  fun v => g ⟨0,v⟩

theorem Running.next (g : Running c) : Running (CTS.next c) := by
  rintro ⟨n,e⟩
  exact g ⟨n+1,e⟩

include h in
theorem following (n : Nat) (l : c.tape.length≤n) (v : Valid u s q c)
    (z : Reach (reading u) s q) (g : Running c) :
    ∃w t x,s≤w ∧ epoch u+w<x ∧ w+4*x<t ∧ Send P (reading u) w t x := by
  induction n generalizing s q c with
  | zero => exact False.elim (g.live (List.length_eq_zero_iff.mp (by omega)))
  | succ n ih =>
    obtain ⟨t,r,e,f⟩ := cycle h v g.live
    rcases shrinks v e with a|a
    · obtain ⟨w,b,d,p,j⟩ := ih (by omega) f (.step z e) g.next
      have := e.progress
      exact ⟨w,b,d,by omega,j⟩
    obtain ⟨x,k,u,m⟩ := distance h a
    exact ⟨s,t,x,Nat.le_refl _,k,u,q,r,z,e,a,m⟩

include h in
theorem continuing (n : Nat) (g : Running (CTS.initial P u)) :
    ∃s,∃q : State P,∃c,n≤s ∧ Valid u s q c ∧ Reach (reading u) s q ∧ Running c := by
  induction n with
  | zero => exact ⟨_,_,_,Nat.le_refl _,initial h P,.start,g⟩
  | succ n ih =>
    obtain ⟨s,q,c,l,v,z,f⟩ := ih
    obtain ⟨t,r,e,k⟩ := cycle h v f.live
    have := e.progress
    exact ⟨t,r,_,by omega,k,.step z e,f.next⟩

include h in
/-- Infinite runs produce contacts at unbounded times and distances.
Each individual timer has finite support and finite lifetime. -/
theorem repeats (g : Running (CTS.initial P u)) (N : Nat) :
    ∃s t x,N≤s ∧ epoch u+s<x ∧ s+4*x<t ∧ Send P (reading u) s t x := by
  obtain ⟨i,q,c,l,v,z,f⟩ := continuing h N g
  obtain ⟨s,t,x,y,u⟩ := following h _ (Nat.le_refl _) v z f
  exact ⟨s,t,x,Nat.le_trans l y,u⟩

end Rule30.TrackPointer
