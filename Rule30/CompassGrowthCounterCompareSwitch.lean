import Rule30.CompassGrowthCounterCompareDirect

/-!
The original late DECJZ writes at physical site zero. Its bit
selects the next control state. Either value set at that exact
stationary site yields the corresponding sequence of later
states under the same online walker, without a reset.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
open Clock (Crop Edited after align)
open Guard (stamp center)
open Fast.Timer (detector fires)

variable {k : Nat} (p : Program k) (c : State k) (i loss : Nat) (q : Label k) (m : Nat)

def distance := displacement p c.pc (total c) i loss q m
def direct := Guard.seed p c (distance p c i loss q m)
def samples (b : Bool) := Guard.samples p c (distance p c i loss q m) i b

theorem unchanged {d : State k} (e : c.pc=d.pc) (r : total c=total d) :
    distance p c i loss q m=distance p d i loss q m := by simp [distance,e,r]

theorem continuing {s : Nat → Crop} {d : Nat} (b : Bool)
    (a : Edited s (Guard.seed p c d) (stamp p c i) (Guard.site p c d i) b) (n : Nat) :
    let v := Guard.marked p c i b
    let t := stamp p c i+Clock.date (jump v) (move v) n
    let z := align (center s t)
    let r := source p (update p (current p c i) b) n
    Clock.Walker.track (center s) t=.back 0 ∧ report z=⟨k,p,r⟩ ∧ bit z=expected p r := by
  let v := Guard.marked p c i b
  let u := stamp p c i
  let j := Clock.date (jump v) (move v) n
  have y := Guard.later p c d i b a
  obtain ⟨g,l⟩ := Guard.marked_ready p c i b
  have h : Live p (update p (current p c i) b) (move v) := by
    rw [show v=write (output p c i) b from rfl,relation]
    exact (live p c i).selected b |>.2.2.2.2.2
  have e : (move v).data=Ruler.frame v.data (jump v) := rfl
  have z := Clock.read_at h y l e n
  refine ⟨?_,z.1,z.2.1⟩
  have r : ∀ k, Clock.remaining (center s) 1 (u+k)=Clock.remaining (after (center s) u) 0 k := by
    intro k
    induction k with
    | zero => exact Guard.due p c d i b a
    | succ k ih => rw [←Nat.add_assoc,Clock.remaining,ih];rfl
  have w := (Clock.observe (v:=v) (y 0) l g (Ruler.origin _).symm).2.2.2
  rw [Clock.Walker.returns (Guard.clean p c d i b a)]
  change Clock.remaining (center s) 1 (u+j)=0
  rw [r,Clock.reloaded (after (center s) u) w j (by unfold j Clock.date;omega)]
  exact (Clock.due h y l e j).mpr ⟨n,rfl⟩

variable {p c i loss q m}

namespace Direct

theorem command (v : Direct p c i loss q m) :
    let t := date p c.pc (Table.total c) i loss q m
    let x := run (direct p c i loss q m) t
    let y := current p c i
    let z := output p c i
    x 0=bit z ∧ (detector.fires x ↔ active p c i=0) ∧
      relay z=⟨k,p,update p y (x 0)⟩ ∧ update p y (x 0)=Two.step p y := by
  have h := Guard.gate p c (distance p c i loss q m) i
  have g : Guard.site p c (distance p c i loss q m) i=0 := v.position
  dsimp only at h ⊢
  rw [g] at h
  rw [v.timing,direct,h.1,h.2.1]
  have y : expected p (source p c i)=decide (active p c i=0) := by
    change expected p (current p c i)=_
    rw [expected,if_pos v.test];rfl
  refine ⟨h.2.1.symm,?_,?_,actual _ _⟩
  · rw [fires,h.1,h.2.1,y,decide_eq_true_iff]
  rw [relation,show source p c i=current p c i from rfl,actual]
  exact (live p c i).observe.2.2.1

theorem selected (v : Direct p c i loss q m) (b : Bool) (n : Nat) :
    let s := samples p c i loss q m b
    let t := date p c.pc (Table.total c) i loss q m
    let z := write (output p c i) b
    let r := update p (current p c i) b
    let u := t+Clock.date (jump z) (move z) n
    let x := align (center s u)
    Edited s (direct p c i loss q m) t 0 b ∧
      (s t).data 0=b ∧ relay z=⟨k,p,r⟩ ∧
      Clock.Walker.track (center s) u=.back 0 ∧
      report x=⟨k,p,source p r n⟩ ∧ bit x=expected p (source p r n) := by
  let d := distance p c i loss q m
  have g : Guard.site p c d i=0 := v.position
  have a := Guard.built p c d i b
  have y := continuing p c i b a n
  rw [g] at a
  dsimp only
  rw [v.timing]
  refine ⟨a,?_,?_,y⟩
  · have f := (a.2 0).1
    rw [Clock.after,Nat.add_zero,run] at f
    change (Guard.samples p c d i b (stamp p c i)).data 0=_
    rw [f,replace,if_pos rfl]
  rw [relation]
  exact (live p c i).selected b |>.2.2.1

end Direct

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
