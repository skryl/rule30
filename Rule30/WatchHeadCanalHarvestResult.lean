import Rule30.WatchHeadCanalHarvestWitness

/-! The earlier generated write can be essential for a correct,
well-timed report after unboundedly many later misses. A test at
the final marked launch distinguishes this from a causal receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harvest

variable (m : Nat) (p a b : Bool)

theorem exactStep (i : Nat) :
    (goal m p).marked (current m p a b i) ↔ p=true ∧ a=true ∧ i=count m := by
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := (answer m p a b).mp ⟨i,h⟩
    refine ⟨rfl,rfl,?_⟩
    rcases Nat.lt_trichotomy i (count m) with f|f|f
    · exact False.elim ((prior m b i f).2 h)
    · exact f
    rw [show i=count m+1+(i-(count m+1)) by omega,current,Latch.Scan.add] at h
    exact False.elim (Queue.silent (p:=goal m true) (event m b).2.2 _ h)
  rintro ⟨rfl,rfl,rfl⟩
  exact (event m b).2.1

def code := Wire.encode (distance m)
def sender := Wire.sender (distance m) p a b

theorem works :
    let x := (code m).row [p,a,b]
    let q := sender m p a b
    x=q.x ∧ q.Loaded (prog m p) ∧
    (Watched.alarm.eventually x ↔ marked m p a b) ∧
    (∀ i, q.RawReport [1,0,5*m+5,0,0] 3 i 0 ↔ p=true ∧ a=true ∧ i=count m) ∧
    (p=true ∧ a=true → Watched.Control.First x (trigger m b+delay m b)) ∧
    (¬(p=true ∧ a=true) → ∀ t, ¬Watched.alarm.fires (run x t)) := by
  intro x q
  have h := (Wire.works (distance m) p a b).2.2.1
  refine ⟨Wire.installed ..,loaded ..,h.trans ((Wire.answer p a b).trans (answer m p a b).symm),
    fun i => (seen (distance m) m p a b i).trans (exactStep m p a b i),?_,?_⟩
  · rintro ⟨rfl,rfl⟩
    unfold x code
    rw [Wire.installed,(bounds m b).2.2]
    exact Wire.timing (distance m) true true b
  intro g t f
  exact g ((Wire.answer p a b).mp (h.mp ⟨t,f⟩))

theorem positive :
    let q := sender m true true b
    let u := elapsed m b
    let k := count m
    let t := trigger m b
    let d := delay m b
    let w := 8*Wire.last true b
    0<d ∧ d≤244 ∧
    Age.Run (prog m true) q 0 k u ∧ q.Mark 5 3 (q.row u) ∧
    (∀ i<k, ¬q.RawReport [1,0,5*m+5,0,0] 3 i 0) ∧
    Watched.Control.First q.x (t+d) ∧
    ¬q.Mark 5 3 (Fork.viewed q 7 w (t-w)) ∧
    ¬Watched.alarm.eventually (Fork.cut q 7 w) ∧
    ¬q.Mark 5 3 (Fork.viewed q (3*k+1) t 0) ∧
    Watched.Control.First (Fork.cut q (3*k+1) t) d := by
  have h := bounds m b
  have g := timed (distance m) m b
  have f := early (distance m) m b
  have z := works m true true b
  have s := z.2.2.2.2.1 ⟨rfl,rfl⟩
  rw [z.1] at s
  exact ⟨h.1,h.2.1,g.1,g.2.2.1,g.2.2.2.2.1,s,f.2.2.2.2.2.2.2,f.2.2.2.2.2.1,late m b⟩

theorem constant :
    count (14*m)=8+70*m ∧ delay (14*m) false=115 ∧ delay (14*m) true=230 := by
  have r : span (14*m)%129=121 := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [span,show 3*count (14*(m+1))=3*count (14*m)+210 by unfold count;omega,
        Nat.pow_add,Nat.mul_mod,←span,ih,show 2^210%129=1 by decide]
  have h := scale (14*m)
  have q : delay (14*m) false=115 := by
    simp [delay,trigger,elapsed,age,distance,Wire.stamp]
    omega
  have := (separate (14*m)).2.2
  exact ⟨by unfold count;omega,q,by omega⟩

theorem casesAtZero :
    count 0=8 ∧ distance 0=7268309 ∧ trigger 0 false=939523784 ∧
    trigger 0 true=939523656 ∧ delay 0 false=115 ∧ delay 0 true=230 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harvest
