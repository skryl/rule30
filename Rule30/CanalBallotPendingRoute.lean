import Rule30.CanalBallotPendingSeed
import Rule30.CanalBallotRepairRaw

/-! Physical routing from the generated result. Only a command-20
change on a row with a low initial head can delay the pulse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
open Meter.Thirteen (FirstAt)
set_option Elab.async false

variable {x : Row} {b s : Int} {p q c u v : Bool} {i k t : Nat}

theorem genuine (x : Row) (s : Int) : path x s false false=run x := by
  funext i
  simp only [path,remaining,decision,branch,Gate.ordinary,←run_add]
  split
  · rfl
  split
  · rw [show 53+(i-53)=i by omega]
  rw [show 53+11+(i-64)=i by omega]

theorem headChange (x : Row) (b : Int) :
    path x (b-41) true false=Repair.intervene x 53 (b-22) := by
  funext i
  rw [path,Repair.intervene]
  split
  · rfl
  simp only [remaining,decision,branch,Gate.ordinary,←run_add,show b-41+19=b-22 by omega]
  split
  · rfl
  rw [show 11+(i-64)=i-53 by omega]

theorem decisionChange (x : Row) (b : Int) :
    path x (b-41) false true=Repair.intervene x 64 (b-14) := by
  funext i
  simp only [path,Repair.intervene,remaining,decision,branch,Gate.ordinary,←run_add,
    show b-41+27=b-14 by omega,show 53+11=64 by decide]
  split
  · rw [if_pos (by omega)]
  split
  · rw [show 53+(i-53)=i by omega]
  rfl

theorem after64 (x : Row) (s : Int) (u v : Bool) (i : Nat) :
    path x s u v (64+i)=run (remaining x s u v) i := by
  rw [path,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem later (x : Row) (s : Int) (u v : Bool) (a : 64≤t) (i : Nat) :
    path x s u v (t+i)=run (path x s u v t) i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_assoc,after64,after64,run_add]

theorem Seed.early (h : Seed x b p q c) (u v : Bool) (k : Nat) (a : i<64) :
    ¬hit (path x (b-41) u v i) (b-41-41*↑k) := by
  by_cases r : i<53
  · rw [path,if_pos r]
    exact h.one.1.dark k _ r
  rw [path,if_neg r,if_pos a]
  exact (h.two u).1.dark k _ (by omega)

theorem Seed.deliver (h : Seed x b p q c) (a : admissible u v=true)
    (r : active p q c u v=true) (k : Nat) :
    let y := path x (b-41) u v
    let t := 129+late p q v+129*k
    FirstAt (fun i => hit (y i) (b-41-41*↑k)) t ∧
    Pulse (y t) (b-41-41*↑k) := by
  have g := checked p q c u v
  rw [check,a,if_neg (by decide),if_pos r] at g
  obtain ⟨t,z⟩ := (h.tail u v).emit g (by unfold late;split <;> decide)
  obtain ⟨⟨j,w⟩,y⟩ := Canal.deliver t z k
  dsimp only [FirstAt]
  rw [show 129+late p q v+129*k=64+(65+late p q v+129*k) by omega,after64]
  refine ⟨⟨j,?_⟩,y⟩
  intro i f
  by_cases d : i<64
  · exact h.early _ _ _ d
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
  rw [after64]
  exact w _ (by omega)

theorem Seed.lock (h : Seed x b p q c) (a : admissible u v=true)
    (r : active p q c u v=false) :
    trace (remaining x (b-41) u v) (b-41) 76 496 ∧
    Locked (run (remaining x (b-41) u v) 496) (b-41) 572 := by
  have g := checked p q c u v
  rw [check,a,if_neg (by decide),r,if_neg (by decide)] at g
  exact (h.tail u v).lock g (by decide)

theorem Seed.deny (h : Seed x b p q c) (a : admissible u v=true)
    (r : active p q c u v=false) (k i : Nat) :
    ¬hit (path x (b-41) u v i) (b-41-41*↑k) := by
  by_cases d : i<64
  · exact h.early _ _ _ d
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
  rw [after64]
  obtain ⟨t,z⟩ := h.lock a r
  exact (t.off z.forever) k j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
