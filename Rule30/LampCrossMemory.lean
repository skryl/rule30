import Rule30.LampCrossRead
import Rule30.LampCrossUndo

/-!
Read back the actual receiving row and the actual alarm row of
any recorded transaction. The decoder is given only the positive
word in a single final row and an index counting back from that row.
-/
namespace Rule30.Quick.LampCross
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def rewind : Nat → Nat → Nat
  | 0, z => z
  | n+1, z => old (rewind n z)

/-- Reverse the given number of ticks on the positive half-line. -/
def restore (z d : Nat) := recover d (z >>> d)

def arrivalWord (z : Nat) := restore z (560-arrivalTick (old z))
def alarmWord (z : Nat) := restore z (560-(8*index (old z)+15))
def stored (z : Nat) := (arrivalWord z).testBit 6
def low (z : Nat) := !(alarmWord z).testBit 1

variable {x : Nat}

theorem history (h : Ready x) (s : List Bool) : rewind s.length (replay x s)=x := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih =>
    rw [replay,List.length_cons,rewind,ih (stays h a),previous h]

theorem append (x : Nat) (s t : List Bool) : replay x (s++t)=replay (replay x s) t := by
  induction s generalizing x with
  | nil => rfl
  | cons b s ih => rw [List.cons_append,replay,replay,ih]

/-- Recover all of sites 1,2,... at the instant of the write to
site 7, including that very cell. -/
theorem arrivalRow (h : Ready x) (b : Bool) :
    Holds (flip (run (row x) (arrivalTick x)) 7 b) 1 (arrivalWord (block x b)) := by
  let v := joint (sweep (base x) (time x)) false b
  have p : Holds (flip (run (row x) (arrivalTick x)) 7 b) 1 v := by
    rw [arrivalTick,run_add,h.round]
    change Holds (receive (row (base x)) (time x) false b) 1 v
    rw [arrival (show Ready (base x) from h.stable _) (show time x≤5 from (range _).2)]
    exact right _ _
  rw [arrivalWord,previous h,restore,p.restore (physical h b)]
  exact p

/-- Recover the whole positive half-line eight ticks after the
intermediate gate. In particular it includes the actual site 2
of the stationary 000 detector. -/
theorem alarmRow (h : Ready x) (b : Bool) :
    let v := evaluate (row (base x)) (time x) false b
    Holds (run v 8) 1 (alarmWord (block x b)) := by
  have a := (resume h b).2.1.1
  let v := evaluate (row (base x)) (time x) false b
  have p : Holds (run v 8) 1 (sweep (joined x b) 7) := by
    rw [show 8=1+7 by decide,run_add,show run v 1=row (joined x b) from (resume h b).1,
      a.partial 7 (by decide)]
    exact right _ _
  have k := (bound h).1
  have e : run (run v 8) (560-(8*index x+15))=row (block x b) := by
    rw [←run_add,show 8+(560-(8*index x+15))=1+8*(69-index x) by omega,
      run_add,show run v 1=row (joined x b) from (resume h b).1,a.round]
    rfl
  rw [alarmWord,previous h,restore,p.restore e]
  exact p

theorem bit (h : Ready x) (b : Bool) : stored (block x b)=b := by
  have k := (arrivalRow h b) 6
  have z := ((nextTurn h).propagation false b).2.2
  rw [Bool.false_xor] at z
  exact k.symm.trans (by rw [arrivalTick,run_add];exact z)

theorem reading (h : Ready x) (b : Bool) :
    low (block x b)=(polarity x ^^ b) := by
  have a := (resume h b).2.1.1
  let v := evaluate (row (base x)) (time x) false b
  have p : run v 8 0=false ∧ run v 8 1=false := by
    rw [show 8=1+7 by decide,run_add,show run v 1=row (joined x b) from (resume h b).1,
      a.partial 7 (by decide)]
    exact ⟨rfl,a.at7.1⟩
  have e : run v 8 2=(alarmWord (block x b)).testBit 1 := (alarmRow h b) 1
  have k : alarm.fires (run v 8) ↔ (polarity x ^^ b)=true := (resume h b).2.2.alarm
  rw [alarm,gate_iff,p.1,p.2,e,and_iff_right rfl,and_iff_right rfl] at k
  exact (show ∀ i j : Bool, (i=false ↔ j=true) → (!i)=j by decide) _ _ k

/-- After *any* prefix and *any* suffix of later tests, the number
of later blocks and final positive word suffice to recover the input
to this block, its receiving bit and its stationary decision. -/
theorem snapshot (h : Ready x) (s : List Bool) (b : Bool) (t : List Bool) :
    let y := replay x s
    let z := rewind t.length (replay x (s++b::t))
    let v := evaluate (row (base y)) (time y) false b
    old z=y ∧ stored z=b ∧
      Holds (flip (run (row y) (arrivalTick y)) 7 b) 1 (arrivalWord z) ∧
      Holds (run v 8) 1 (alarmWord z) ∧ (alarm.fires (run v 8) ↔ low z=true) ∧
      (Pace.clocked.fires (run v 10) ↔ low z=false) ∧
      (low z=true → Pace.clocked.fires (run v 18)) := by
  have k := readyReplay h s
  have p := (resume k b).2.2
  rw [append,replay,history (stays k b)]
  dsimp only
  rw [reading k]
  exact ⟨previous k b,bit k b,arrivalRow k b,alarmRow k b,
    p.alarm,p.early.trans (by simp),p.delay⟩

end Rule30.Quick.LampCross
