import Rule30.TrackSpoolSecond

/-! A source-side halt classification with two independently placed
exceptional bits. After both carries, the surviving pairs precede
all zero letters. If the control has dropped, one thinning sweep
eliminates every remaining high. -/
namespace Rule30.TrackSpool.Second
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

theorem shape (n : Nat) (p : Bool) (u : Count) (bs : Word) :
    ∃ a c,flush n p u bs=letters a++Choice.zeros c ∧ (u≠.none ∨ p=false → a=0) := by
  induction bs generalizing u with
  | nil => exact ⟨0,0,rfl,fun _ => rfl⟩
  | cons b bs ih =>
    obtain ⟨a,c,e,t⟩ := ih (u.step b)
    rw [flush,e]
    cases b
    · rw [show write n p u false=[] by cases u <;> rfl,List.nil_append]
      exact ⟨a,c,rfl,fun _ => t (Or.inl (by cases u <;> decide))⟩
    cases u
    · cases p
      · rw [t (Or.inr rfl),show letters 0=[] from rfl,List.nil_append]
        exact ⟨0,n*2+c,Lanes.extend _ _ _,fun _ => rfl⟩
      refine ⟨n*4+a,c,?_,by simp⟩
      rw [←Line.extend,List.append_assoc];rfl
    · rw [t (Or.inl (by decide)),show letters 0=[] from rfl,List.nil_append]
      exact ⟨0,n/2+c,Lanes.extend _ _ _,fun _ => rfl⟩
    rw [t (Or.inl (by decide)),show letters 0=[] from rfl,List.nil_append]
    exact ⟨0,n*2+c,Lanes.extend _ _ _,fun _ => rfl⟩

theorem done (d : Nat) {bs : Word} (h : Count.fits .none bs) (q : 0<bs.count false) :
    Halts CTS.next CTS.halted (Depth.source d bs) := by
  have z : (Count.finish .none bs).clear=false := by
    have a := Count.amount h
    cases e : Count.finish .none bs <;> rw [e] at a <;>
      first | rfl | simp [Count.val] at a;omega
  change Weave.Stops machine.compile (true,Depth.word d 0 bs)
  rw [Track.shifted machine _ (d+3),Weave.Machine.state,Weave.Machine.state,
    Cross.stateAt d _ (Nat.le_refl _)]
  have e : machine.turn (true,Depth.word d (d+1) bs)=Depth.scan (Depth.maximum d) Count.none.p bs :=
    Depth.lastWalk _ _ _
  rw [e,next _ h (even _),z]
  obtain ⟨a,c,g,_⟩ := shape (Depth.maximum d) (Count.finish .none bs).p .none bs
  rw [g]
  exact Lanes.flatten _ _

theorem halts (d : Nat) {bs : Word} (ne : bs≠[]) (h : Count.fits .none bs) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔ 0<bs.count false := by
  by_cases q : 0<bs.count false
  · exact iff_of_true (done _ h q) q
  rw [Cross.detects d (show Cross.Admissible bs from ⟨ne,by omega⟩)];omega

theorem gate (d : Nat) {bs : Word} (ne : bs≠[]) (h : Count.fits .none bs) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔ (Count.finish .none bs).clear=false := by
  rw [halts _ ne h]
  have p : (Count.finish .none bs).val=bs.count false := by
    rw [Count.amount h,Count.val,Nat.zero_add]
  rw [←p];cases Count.finish .none bs <;> decide

end Rule30.TrackSpool.Second
