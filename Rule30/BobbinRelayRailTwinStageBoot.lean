import Rule30.BobbinRelayRailTwinStage

/-!
The two operands are individual cells, at rays 28 and 11. The
remaining row is common. The first thirteen ticks establish the
marker pair and expose exactly the supplied raw program.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem pins (a b : Bool) (s : Tape) :
    seed a b s 28=(!a) ∧ seed a b s 11=(!b) := by
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem front_change (a b v : Bool) (s : Tape) :
    replace (seed a b s) 28 (!v)=seed v b s := by
  have same (a b v : Bool) (i : Fin 46) :
      i.val≠28 → (head a b).testBit i.val=(head v b).testBit i.val := by decide +revert +kernel
  funext i
  rw [replace]
  split
  · subst i;exact (pins v b s).1.symm
  rw [seed,seed,Rec.concat,Rec.concat]
  split
  · exact same a b v ⟨i,by assumption⟩ (by assumption)
  rfl

theorem rear_change (a b v : Bool) (s : Tape) :
    replace (seed a b s) 11 (!v)=seed a v s := by
  have same (a b v : Bool) (i : Fin 46) :
      i.val≠11 → (head a b).testBit i.val=(head a v).testBit i.val := by decide +revert +kernel
  funext i
  rw [replace]
  split
  · subst i;exact (pins a v s).2.symm
  rw [seed,seed,Rec.concat,Rec.concat]
  split
  · exact same a b v ⟨i,by assumption⟩ (by assumption)
  rfl

theorem first (a b : Bool) (s : Tape) :
    Window (seed a b s) 0 46 (head a b).testBit := by
  intro i h
  rw [Nat.zero_add,seed,Rec.concat,if_pos h]

theorem tail_ok (a b : Bool) (s : Tape) : At (seed a b s) 46 (tail b) := by
  have e : ∀ i<46,seed a b s i=(head a b).testBit i := by
    simpa only [Nat.zero_add] using (show ∀ i<46,seed a b s (0+i)=(head a b).testBit i from
      first a b s)
  apply (launch e (tail b).length).trans
  cases a <;> cases b <;> decide +kernel

theorem prepared (a b : Bool) (s : Tape) :
    At (frame a b s) 46 (rear b) ∧ Future (frame a b s) 46 (marker a) ∧
    drop (frame a b s) 46=s := by
  have t : Live.fits 44 (head a b) (before.reverse++marker a)=true := by
    cases a <;> cases b <;> decide +kernel
  obtain ⟨h,f⟩ := Live.split (Live.fits_ok (first a b s) t)
  refine ⟨h.extend (b:=tail b) ?_,f,?_⟩
  · rw [reverse_cancel]
    exact tail_ok _ _ _
  change trace (steps (seed a b s) 13) 46 13=before at h
  rw [frame,Growth.Repeat.before,h,seed,Rec.tail,Growth.Repeat.packed]


theorem boot (a b : Bool) (s : Tape) :
    Primed (frame a b s) 46 pulse 0 (marker a) ∧
    At (frame a b s) 46 (train pulse (rear b) 0) := by
  obtain ⟨h,f,_⟩ := prepared a b s
  refine ⟨⟨rfl,?_,rfl,f⟩,h⟩
  have p := (At.take (a:=before) (b:=tail b) h).1
  exact (At.take (a:=pulse.take 4) (b:=before.drop 4) p).1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
