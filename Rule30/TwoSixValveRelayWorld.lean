import Rule30.TwoSixValveRelayLoop

/-!
Lift the contact to the ordinary unshifted line. At the same time
the old head sees exactly the same stream on both futures. Different
sample dates selected by the scheduler are necessary for feedback.
-/
namespace Rule30.Two.Six.Valve.Relay
open Ray (Table)
open Ray.Field (Board)
open Log (Entry labels)

variable {m : Nat} {s : Board} {p : Table m} {z : Entry m}

theorem Live.index (h : Live s p z) : 10≤(station s).out.start := by
  obtain ⟨w,_,a⟩ := h.ready.data.old
  let q := select z.1 (data z.2 0) (p z.1)
  have v := (a.sent (Log.label_legal q.1)).result.limit
  have r := positive a h.ready.data.ok q.1
  rw [(placement h a).1]
  simp only [stage,port,ALU.Latch.start,ALU.hold]
  unfold q at v r
  rw [v,Log.raw,←List.append_assoc w]
  exact r

theorem Live.west (h : Live s p z) :
    (station s).out.row.tap (station s).out.start< -2 := by
  obtain ⟨k,_,e⟩ := (cycle h).before
  rw [e]
  have v := Log.calibration_at h.ready
  exact Relay.west (v.after k) (h.head.after v k) (Nat.le_trans (by decide) h.index)

theorem Live.shield (h : Live s p z) (t : Nat) (j : Int) (a : -2≤j) :
    (((station s).out.input true).after t).row j=
    (((station s).out.input false).after t).row j :=
  (Ruler.front (front (station s).out.row (station s).out.start) t).2 _ (Int.lt_of_lt_of_le h.west a)

theorem translate (x : Row) (a : Int) (t : Nat) (j : Int) :
    run (fun i => x (i-a)) t (j+a)=run x t j := by
  induction t generalizing j with
  | zero => simp [run]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,show j+a-1=j-1+a by omega,
      show j+a+1=j+1+a by omega,ih,ih,ih]

namespace Loop

def seed := (install (Log.input table start)).row
def place (k : Nat) := (contact k).row.tap (contact k).start+↑(tick k)
def restart (k : Nat) (e : Bool) : Row := fun j =>
  ((contact k).input e).row (j-↑(tick k))

theorem ordinary (k : Nat) : restart k false=run seed (tick k) := by
  funext j
  rw [restart,show (contact k).input false=(contact k).row from rfl,(installed k).1]
  simp only [Board.after,Ruler.frame,Int.sub_add_cancel,seed]

theorem changed (k : Nat) (j : Int) :
    restart k true j≠run seed (tick k) j ↔ j=place k := by
  rw [←ordinary k,restart,restart,one_cell,place]
  omega

theorem shifted (k : Nat) (e : Bool) (t : Nat) (j : Int) :
    run (restart k e) t (j+↑t+↑(tick k))=(((contact k).input e).after t).row j :=
  translate ((contact k).input e).row _ _ _

theorem physical (k : Nat) (e : Bool) :
    ∃ d : Nat, 0<d ∧ ∀ n, ∀ j : Int,
      let t := d+Log.time (future k e) n
      run (restart k e) t (j+↑t+↑(tick k))=(row k e n).row j := by
  obtain ⟨d,b,a⟩ := orbit k e
  refine ⟨d,b,fun n j => ?_⟩
  dsimp only
  rw [shifted,(a n).1]

theorem identical (k t : Nat) (j : Int) (a : -2≤j) :
    run (restart k true) t (j+↑t+↑(tick k))=
    run (restart k false) t (j+↑t+↑(tick k)) := by
  rw [shifted,shifted]
  exact (initial k).shield t j a

def destination (e : Bool) : Ray.Label 2 := if e then 2 else 0

private theorem emission {s : Board} {u : Entry 2} {e : Bool}
    (h : Live s table u) (l : u.1=1) (b : (signal s 2).row (-2)=e) :
    Report (plan s 2) (signal s 2) (destination e) := by
  have q := report (plan s 2) ((Log.calibration_at h.ready).after (plan s 2).elapsed)
    (fits h.ready h.head)
  change Report _ (signal s 2) ((plan s 2).pick (signal s 2)).1 at q
  have c : ((plan s 2).pick (signal s 2)).1=destination e := by
    rw [Plan.pick,b,info h.ready]
    simp only [l]
    cases e <;> rfl
  rw [c] at q
  exact q

theorem branch (k : Nat) (e : Bool) :
    Report (plan (future k e) 2) (signal (future k e) 2) (destination e) := by
  have t := record k e
  simp only [Finite.view,Six.encode,State.mk.injEq] at t
  have a : (state e).pc=1 := by cases e <;> rfl
  exact emission (live k e) (t.1.trans a) (reply k e)

theorem timing (k : Nat) :
    ∃ a b : Nat, a≠b ∧ run (restart k false) a (-2+↑a+↑(tick k))=false ∧
      run (restart k true) b (-2+↑b+↑(tick k))=true := by
  have sample (e : Bool) : ∃ a : Nat, run (restart k e) a (-2+↑a+↑(tick k))=e := by
    obtain ⟨j,_,p⟩ := ((cycle (initial k)).feedback e).2
    change future k e=((contact k).input e).after j at p
    refine ⟨j+(plan (future k e) 2).elapsed,?_⟩
    rw [shifted,←Log.after_add,←p]
    exact reply k e
  obtain ⟨a,x⟩ := sample false
  obtain ⟨b,y⟩ := sample true
  refine ⟨a,b,?_,x,y⟩
  rintro rfl
  rw [identical k a _ (by decide),x] at y
  contradiction

end Loop
end Rule30.Two.Six.Valve.Relay
