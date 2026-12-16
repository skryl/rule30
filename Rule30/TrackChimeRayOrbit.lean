import Rule30.TrackChimeRayWalk

/-! The arm appointments, not coordinates, are supplied externally.
Each segment starts exactly where its predecessor left the cursor. -/
namespace Rule30.TrackChime.Ray
open HiddenTile.Ivy.Fifo (Word line)
open Short (Choices)
set_option Elab.async false
set_option maxHeartbeats 160000

variable (p : CTS.Program) (w : Word) (c : Choices) (x : Row)

theorem beginAt (i : Nat) : start p w c (Cone.row p w) i=launchAt p w c i := by
  rw [start,synced,firstDate]

theorem readAt (i : Nat) : time p w c (Cone.row p w) i=sampleAt p w c i := by
  rw [time,synced,secondDate]

theorem progress (i : Nat) :
    start p w c (Cone.row p w) i<time p w c (Cone.row p w) i ∧
    time p w c (Cone.row p w) i+4*Cone.half p w i<start p w c (Cone.row p w) (i+1) := by
  rw [beginAt,beginAt,readAt]
  have := timing p w c i
  omega

theorem increment (i t : Nat) (v : start p w c x i≤t) :
    follow p w c x i (t+1)=step (follow p w c x i t)
      (run x t (follow p w c x i t).site) := by
  have f : ∀n,follow p w c x i n=sweep x (start p w c x i)
      (arm (walk p w c x i).cursor) (n-start p w c x i) := fun _ => rfl
  rw [f,f,show t+1-start p w c x i=t-start p w c x i+1 by omega,
    sweep,Nat.add_sub_of_le v]

theorem physical (i t : Nat) (v : start p w c x i≤t) :
    (follow p w c x i (t+1)).site=(follow p w c x i t).site ∨
      (follow p w c x i (t+1)).site=(follow p w c x i t).site+1 := by
  rw [increment _ _ _ _ _ _ v]
  exact speed _ _

theorem onStart (i : Nat) :
    follow p w c x i (start p w c x i)=arm (walk p w c x i).cursor := by
  simp only [follow,scan,start,Nat.sub_self,sweep]

theorem initial :
    follow p w c x 0 (start p w c x 0)=arm (east (start p w c x 0) (-1)) := by
  rw [onStart]
  simp only [start,walk,free]

theorem connect (i : Nat) :
    follow p w c x (i+1) (start p w c x (i+1))=
      arm (follow p w c x i (start p w c x (i+1))) := by
  rw [onStart]
  simp only [walk,advance,follow,start]

theorem cover (t : Nat) :
    t<start p w c (Cone.row p w) 0 ∨
      ∃i,start p w c (Cone.row p w) i≤t ∧ t<start p w c (Cone.row p w) (i+1) := by
  induction t with
  | zero =>
    by_cases h : 0<start p w c (Cone.row p w) 0
    · exact .inl h
    have := progress p w c 0
    exact .inr ⟨0,by omega,by omega⟩
  | succ t ih =>
    rcases ih with a|⟨i,b,d⟩
    · by_cases h : t+1<start p w c (Cone.row p w) 0
      · exact .inl h
      have := progress p w c 0
      exact .inr ⟨0,by omega,by omega⟩
    by_cases h : t+1<start p w c (Cone.row p w) (i+1)
    · exact .inr ⟨i,by omega,h⟩
    have := progress p w c (i+1)
    exact .inr ⟨i+1,by omega,by omega⟩

theorem occupied (i t : Nat) (a : time p w c (Cone.row p w) i≤t) :
    follow p w c (Cone.row p w) i t=east t (track p w i) := by
  rw [readAt] at a
  rw [follow,synced,trace _ _ _ _ _ a]

theorem literal (i t : Nat) (a : time p w c (Cone.row p w) i≤t) :
    cell p w c (Cone.row p w) i t=raw p w i t := by
  rw [readAt] at a
  rw [cell,synced,reading _ _ _ _ _ a]

end Rule30.TrackChime.Ray
