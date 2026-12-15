import Rule30.TwoSixValveNativePriorityStep

/-!
The line can wait for all three control samples before asking
the writer for its first header. The resulting sentinel, alarm
and arithmetic digits are certified at one common checkpoint.
-/
namespace Rule30.Two.Six.Valve.Native.Priority
open Ray.Field (Board)
open Track (Machine)

variable {x y : Nat} {u v : Machine 0}

theorem setup (r : Track.Reach (board x y) program (state x y) 0 u) :
    512≤u.port.ref.length := by
  have e : Track.Prime (board x y) (payload x y) (Finite.initial (state x y)) u := by
    cases r with
    | initial e => exact e
  obtain ⟨g,l,_⟩ := e.loaded (Loader.calibrated _)
  have len : (payload x y).length=4+3*((1+(x+y+1))+1) := by
    change (Log.bits (Log.table program) ([6]++input x y)).length=_
    rw [Log.size,List.length_append,width]
    rfl
  have p : 9≤u.port.width-1 := by omega
  rw [g.size (show u.port.width=u.port.width-1+1 by omega)]
  exact Nat.pow_le_pow_right (show 0<2 by decide) p

theorem on_time (r : Track.Reach (board x y) program (state x y) 0 u) (z : Track.Line) :
    u.port.now+97<Track.launch u.port z 0 ∧
    Track.launch u.port z 97=Track.launch u.port z 0 := by
  have := setup r
  unfold Track.launch
  omega

theorem delayed (r : Track.Reach (board x y) program (state x y) 0 u)
    (v : Track.Port) (d : Nat) :
    Track.Write (board x y) u.port 97 d v ↔ Track.Write (board x y) u.port 0 d v := by
  simp only [Track.Write,Track.Move,fun z => (on_time r z).2]

/-- The next digit string is read back as a complete ordinary log
record. Its alarm is at the standard moving sensor of the writer. -/
def Result (s : Board) (v : Machine 0) (q : Ray.State 2) :=
  (Track.Output s v true ↔ Two.stopped cascade q) ∧
  ∃ a : Log.Entry 0, Track.Encodes s v a ∧ data a.2=digit (Prime.pack q.x q.y)

theorem result (r : Track.Reach (board x y) program (state x y) 0 u) :
    ∃ v, Step (board x y) u v ∧ Result (board x y) v (target x y) := by
  have e : Track.Encodes (board x y) u (Finite.initial (state x y)) :=
    Track.represented (Loader.calibrated _) (Loader.headed _) r
  obtain ⟨v,d,f,g⟩ := e.step (Loader.headed _) (instruction x y)
  have pc : (Finite.step (instruction x y) (Finite.initial (state x y))).1=0 := by
    apply Fin.ext;omega
  rw [pc] at g
  obtain ⟨a,b,c⟩ := effect x y
  refine ⟨v,(realizes r).mpr d,?_,_,f,?_⟩
  · rw [←c]
    exact ⟨fun h => g.unique h,fun t => t ▸ g⟩
  have z : data (Finite.step (instruction x y) (Finite.initial (state x y))).2 =
      digit (Prime.pack (Two.step (instruction x y) (state x y)).x
        (Two.step (instruction x y) (state x y)).y) :=
    (Finite.record (instruction x y) (state x y) 1).2.1
  rw [z,a,b]

theorem correct (r : Track.Reach (board x y) program (state x y) 0 u)
    (g : Step (board x y) u v) : Result (board x y) v (target x y) := by
  obtain ⟨_,t,f⟩ := result r
  rw [unique g t]
  exact f

theorem available (x y : Nat) :
    ∃ u v, Track.Reach (board x y) program (state x y) 0 u ∧
      (actual (board x y) u).oneHot ∧ Step (board x y) u v ∧
      Result (board x y) v (target x y) := by
  obtain ⟨u,r,_⟩ := Native.available x y
  obtain ⟨v,g,t⟩ := result r
  exact ⟨u,v,r,by rw [decoded r];exact exclusive _ _,g,t⟩

end Rule30.Two.Six.Valve.Native.Priority
