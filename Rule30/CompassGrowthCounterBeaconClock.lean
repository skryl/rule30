import Rule30.CompassGrowthCounterBeaconPulse

/-!
A single physical DECJZ write reaches two destinations. The raw
detector receives the bit and the unchanged interpreter reads the
corresponding continuation, including after a forced one-site edit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Beacon
open Clock (Crop Stream Edited after align date)
open Clock.Walker (fire)

variable {k : Nat} (p : Program k) (c : State k) (t : Nat)
  {s : Nat → Crop}

theorem stream :
    Stream (fun i => Clock.translate (Clock.sample (row p c t) i) (offset p c t))
      (code.row (input p c t)) := by
  rw [prepare]
  exact Clock.translated (Clock.stream (support p c t)) _

theorem motion (a : Stream s (code.row (input p c t))) :
    Clock.Motion s (row p c t).data := by
  rw [prepare] at a
  exact a.shifted

theorem exact (a : Stream s (code.row (input p c t))) (i : Nat) :
    fire (s i) (Clock.Walker.track s i)=true ↔
      ∃ n, i=elapsed (row p c t) n+1 ∧ Two.stopped p (source p c n) := by
  have y : Clock.Walker.Clear s := by
    intro j _ l _
    exact Clock.Walker.readback (motion p c t a) (top p c t) (support p c t) j l
  rw [Clock.Walker.coincide y]
  simpa only [date,Nat.zero_add] using
    Clock.all_ticks (live p c t) (motion p c t a) (top p c t) (g:=0) (Ruler.origin _).symm i

theorem equivalent (a : Stream s (code.row (input p c t))) :
    Halts (Two.step p) (Two.stopped p) c ↔ ∃ i, fire (s i) (Clock.Walker.track s i)=true := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(exact p c t a _).mpr ⟨n,rfl,h⟩⟩
  rintro ⟨i,y⟩
  obtain ⟨n,_,h⟩ := (exact p c t a i).mp y
  exact ⟨n,h⟩

def changed (b : Bool) := write (post (row p c t)) b

def samples (b : Bool) (i : Nat) : Crop :=
  if i=0 then Clock.translate (Clock.sample (row p c t) 0) (offset p c t)
  else Clock.translate (Clock.sample (changed p c t b) (i-1)) (offset p c t+1)

variable (d : branch (p c.pc)=true) (b : Bool)
include d

theorem built : Edited (samples p c t b) (code.row (input p c t)) 1 t b := by
  constructor
  · intro i h
    rw [show i=0 by omega,samples,if_pos rfl]
    exact stream p c t 0
  change Stream (after _ _) (edited p c t b)
  rw [reposition p c t d]
  have a : Scale.Fresh.Ready (changed p c t b).data (-↑(changed p c t b).bound) := by
    change Scale.Fresh.Ready (set (row p c t) b).data (-↑(set (row p c t) b).bound)
    rw [(live p c t).setBit]
    exact Holds.set_ready (live p c t) _
  intro i
  rw [after,samples,if_neg (by omega),show 1+i-1=i by omega]
  exact Clock.translated (Clock.stream a) _ i

variable (a : Edited s (code.row (input p c t)) 1 t b)
include a

theorem shifted : Clock.Motion (after s 1) (changed p c t b).data := by
  have h : Stream (after s 1) (edited p c t b) := a.2
  rw [reposition p c t d] at h
  exact h.shifted

theorem clean : Clock.Walker.Clear s := by
  intro i h j _
  have y : 1≤i := by
    by_cases e : i=0
    · rw [e,Clock.remaining] at h
      contradiction
    omega
  obtain ⟨g,l⟩ := Clock.complete (live p c t) (top p c t) b
  have r := Clock.Walker.readback (shifted p c t d b a) l g (i-1) j
  rw [after,after,←Nat.add_assoc,show 1+(i-1)=i by omega] at r
  exact r

theorem switch (m : Nat) :
    let v := changed p c t b
    fire (s (1+m)) (Clock.Walker.track s (1+m))=true ↔
      ∃ n, m=date (jump v) (move v) n ∧
        Two.stopped p (source p (update p c b) n) := by
  rw [Clock.Walker.coincide (clean p c t d b a),Clock.tail (Clock.start_at s 1).1]
  have h := Clock.continuation (live p c t) (top p c t) b (shifted p c t d b a) m
  have f : ¬Two.stopped p c := by
    intro y
    simp [show p c.pc=.halt from y,branch] at d
  dsimp only at h
  rw [or_iff_right (by intro j;exact f j.2.1)] at h
  exact h

omit d a in
theorem later {v : Window} {q : State k}
    (h : Live p q (move v)) (y : Clock.Motion (after s 1) v.data) (l : Clock.Top v.data)
    (g : Scale.Fresh.Ready v.data (-↑v.width)) (n : Nat) :
    let i := 1+date (jump v) (move v) n
    let z := align (s i)
    Clock.remaining s 1 i=0 ∧ report z=⟨k,p,source p q n⟩ ∧ bit z=expected p (source p q n) := by
  let i := date (jump v) (move v) n
  have e : (move v).data=Ruler.frame v.data (jump v) := rfl
  have z := Clock.read_at h y l e n
  refine ⟨?_,z.1,z.2.1⟩
  have r : ∀ j, Clock.remaining s 1 (1+j)=Clock.remaining (after s 1) 0 j := by
    intro j
    induction j with
    | zero => exact (Clock.start_at s 1).1
    | succ j ih => rw [←Nat.add_assoc,Clock.remaining,ih];rfl
  have j := (Clock.observe (v:=v) (y 0) l g (Ruler.origin _).symm).2.2.2
  change Clock.remaining s 1 (1+i)=0
  rw [r,Clock.reloaded (after s 1) j i (by unfold i date;omega)]
  exact (Clock.due h y l e i).mpr ⟨n,rfl⟩

theorem reach (n : Nat) :
    let v := changed p c t b
    let i := 1+date (jump v) (move v) n
    let z := align (s i)
    let q := source p (update p c b) n
    run (edited p c t b) t 0=b ∧ Clock.Walker.track s i=.back 0 ∧
      report z=⟨k,p,q⟩ ∧ bit z=expected p q := by
  let v := changed p c t b
  let i := date (jump v) (move v) n
  have y := shifted p c t d b a
  obtain ⟨g,l⟩ := Clock.complete (live p c t) (top p c t) b
  have h : Live p (update p c b) (move v) := (live p c t).selected b |>.2.2.2.2.2
  have r := later p h y l g n
  exact ⟨(forced p c t b).2.1,(Clock.Walker.returns (clean p c t d b a) _).mpr r.1,r.2⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Beacon
