import Rule30.BobbinRelayRailTwinJoint

/-!
The two operands are individual cells, at rays 38 and 41. The
remaining row is common. The first eleven ticks establish the
marker pair and expose exactly the supplied raw program.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Joint
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem pins (a b : Bool) (s : Tape) :
    source a b s 38=(!a) ∧ source a b s 41=(!b) := by
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem front_change (a b v : Bool) (s : Tape) :
    replace (source a b s) 38 (!v)=source v b s := by
  have same (a b v : Bool) (i : Fin 56) :
      i.val≠38 → (head a b).testBit i.val=(head v b).testBit i.val := by decide +revert +kernel
  funext i
  rw [replace]
  split
  · subst i;exact (pins v b s).1.symm
  rw [source,source,seed,seed,Rec.concat,Rec.concat]
  split
  · exact same a b v ⟨i,by assumption⟩ (by assumption)
  rfl

theorem rear_change (a b v : Bool) (s : Tape) :
    replace (source a b s) 41 (!v)=source a v s := by
  have same (a b v : Bool) (i : Fin 56) :
      i.val≠41 → (head a b).testBit i.val=(head a v).testBit i.val := by decide +revert +kernel
  funext i
  rw [replace]
  split
  · subst i;exact (pins a v s).2.symm
  rw [source,source,seed,seed,Rec.concat,Rec.concat]
  split
  · exact same a b v ⟨i,by assumption⟩ (by assumption)
  rfl

theorem first (a b : Bool) (s : Tape) :
    Window (seed a b s) 0 56 (head a b).testBit := by
  intro i h
  rw [Nat.zero_add,seed,Rec.concat,if_pos h]

theorem tag_ok (a b : Bool) (s : Tape) : At (seed a b s) 56 (tag b) := by
  have e : ∀ i<56,seed a b s i=(head a b).testBit i := by
    simpa only [Nat.zero_add] using (show ∀ i<56,seed a b s (0+i)=(head a b).testBit i from
      first a b s)
  apply (launch e (tag b).length).trans
  cases a <;> cases b <;> decide +kernel

theorem prepared (a b : Bool) (s : Tape) :
    At (frame a b s) 56 (rearMark b) ∧ Future (frame a b s) 56 (lead a b) ∧
    drop (frame a b s) 56=s := by
  have t : Live.fits 54 (head a b) (dispatch.reverse++lead a b)=true := by
    cases a <;> cases b <;> decide +kernel
  obtain ⟨h,f⟩ := Live.split (Live.fits_ok (first a b s) t)
  refine ⟨h.extend (b:=tag b) ?_,f,?_⟩
  · rw [reverse_cancel]
    exact tag_ok _ _ _
  change trace (steps (seed a b s) 11) 56 11=dispatch at h
  rw [frame,Growth.Repeat.before,h,seed,Rec.tail,Growth.Repeat.packed]

theorem begin (a b : Bool) (s : Tape) :
    At (reference a b s) 56 (rearMark b) ∧ Future (reference a b s) 56 (lead a b) ∧
    Window (reference a b s) 56 1861 plate ∧ drop (reference a b s) 1917=s := by
  obtain ⟨h,f,e⟩ := prepared a b (stock s)
  refine ⟨h,f,fun i l => (congrFun e i).trans (if_pos l),?_⟩
  change drop (frame a b (stock s)) (56+1861)=s
  rw [Rec.split,e,stock,Rec.tail]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Joint
