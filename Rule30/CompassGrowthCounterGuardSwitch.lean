import Rule30.CompassGrowthCounterGuardCrop

/-!
After a raw gate flip the delayed detector and the online walker
read one and the same trajectory. No cursor reset is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
open Clock (Crop Covers Stream Motion Top Edited after align)
open Clock.Walker (fire)
open Ruler (frame)

variable {k : Nat} (p : Program k) (c : State k) (d i : Nat) (b : Bool)
  {s : Nat → Crop}

def marked := write (visit (input p c) i) b

theorem reposition :
    let t := stamp p c i
    replace (run (seed p c d) t) (site p c d i) b=
      left (Clock.shift (marked p c i b).data t) d := by
  let t := stamp p c i
  let v := visit (input p c) i
  have g : v.data=frame (code.row (input p c)) t := by
    have h := (loop p c i).1
    rw [started] at h
    exact h
  dsimp only
  rw [seed,translated,run_left]
  have y := Clock.edit_site g b
  change replace (left _ _) _ _=left (Clock.shift (write v b).data t) d
  rw [←y]
  funext j
  change replace _ _ _ j=replace _ _ _ (j+↑d)
  rw [replace,replace]
  split <;> split <;> first | rfl | unfold site v t at *;omega

def samples (r : Nat) := retreat (Clock.interrupt (input p c) i b r) d

theorem built : Edited (samples p c d i b) (seed p c d) (stamp p c i) (site p c d i) b := by
  have y := Clock.built p c i b
  change Edited _ _ _ _ _ at y
  have z : Clock.tickAt (input p c) i=stamp p c i := by rw [Clock.tickAt,started];rfl
  rw [z] at y
  constructor
  · intro r l
    rw [seed,translated,run_left]
    have a := y.1 r l
    refine ⟨congrArg (fun f => left f d) a.1,?_⟩
    intro j h
    change j< -↑((Clock.interrupt (input p c) i b r).radius+d:Nat) ∨
      ↑((Clock.interrupt (input p c) i b r).radius+d:Nat)<j at h
    exact a.2 (j+↑d) (by omega)
  have a := retreated y.2 d
  rw [reposition]
  have f := (loop p c i).1
  rw [started] at f
  rw [stamp,Clock.edit_site f b] at a
  exact a

theorem marked_ready :
    Scale.Fresh.Ready (marked p c i b).data (-↑(marked p c i b).width) ∧
      Top (marked p c i b).data := by
  have z := (installed p c).trajectory i
  have h : Top (state (initial p c) i).data := by rw [z.2.1];exact (Clock.upper p c).after _
  rw [marked,visit,started]
  exact Clock.complete z.1 h b

variable (a : Edited s (seed p c d) (stamp p c i) (site p c d i) b)
include a

theorem later : Motion (after (center s) (stamp p c i)) (marked p c i b).data := by
  have r := a.2
  rw [reposition] at r
  exact centered r (marked_ready p c i b).2

theorem early : ∃ z : Nat → Crop, Stream z (seed p c d) ∧
    ∀ r<stamp p c i, center s r=center z r := by
  let z := fun r => if r<stamp p c i then s r else sample p c d r
  refine ⟨z,?_,?_⟩
  · intro r
    unfold z
    split
    · rename_i h;exact a.1 r h
    exact stream p c d r
  intro r h
  simp [center,z,h]

theorem due : Clock.remaining (center s) 1 (stamp p c i)=0 := by
  obtain ⟨z,h,f⟩ := early p c d i b a
  rw [(Clock.same_before f).1 _ (Nat.le_refl _)]
  apply (Clock.due (installed p c) (motion p c d h) (Clock.upper p c)
    (g:=0) (Ruler.origin _).symm _).mpr
  exact ⟨i,by rw [Clock.date,Nat.zero_add];rfl⟩

theorem clean : Clock.Walker.Clear (center s) := by
  intro r l j g
  let t := stamp p c i
  by_cases h : r<t
  · have u : r+1+jump (align (center s r))≤t := by
      by_cases q : r+1+jump (align (center s r))≤t
      · exact q
      exact False.elim ((Clock.next_at l).2 t h (by omega) (due p c d i b a))
    obtain ⟨z,m,f⟩ := early p c d i b a
    rw [f _ h,f _ (show r+j<t by omega)]
    exact Clock.Walker.readback (motion p c d m) (Clock.upper p c) (support p c) r j
  obtain ⟨v,x⟩ := marked_ready p c i b
  have y := Clock.Walker.readback (later p c d i b a) x v (r-t) j
  rw [after,after,←Nat.add_assoc,show stamp p c i+(r-t)=r by unfold t at *;omega] at y
  exact y

theorem switch (m : Nat) :
    let v := marked p c i b
    let r := stamp p c i+m
    let q := source p c i
    fire (center s r) (Clock.Walker.track (center s) r)=true ↔
      (m=0 ∧ Two.stopped p q ∧ b=true) ∨
      ∃ j, m=Clock.date (jump v) (move v) j ∧
        Two.stopped p (source p (update p q b) j) := by
  have z := (installed p c).trajectory i
  have h : Top (state (initial p c) i).data := by rw [z.2.1];exact (Clock.upper p c).after _
  have y := later p c d i b a
  rw [marked,visit,started] at y
  dsimp only
  rw [Clock.Walker.coincide (clean p c d i b a),Clock.tail (due p c d i b a),
    marked,visit,started]
  exact Clock.continuation z.1 h b y m

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
