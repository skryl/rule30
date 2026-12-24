import Rule30.BobbinLogicTailPrimeEpochSwitchStripGrowth
import Rule30.BobbinLogicTailPrimeEpochSwitchStripMeasure

/-! An interior control operation recurring indefinitely on the same
growing, reversible word. The three exits are selectable with a common
arbitrary payload. No claim of arbitrary sequences of exits is made. -/
namespace Rule30.WriteChain.Strip

def init (p : Port) (v : Word) :=
  load (false::false::false::false::false::decide (p=.ready)::decide (p=.clear)::v)

theorem programmed (p : Port) (v : Word) :
    let w := evolve (init p v) 3
    Pair w true false ∧ route w=p := by
  cases p <;> exact ⟨⟨⟨rfl,rfl⟩,rfl,rfl⟩,rfl⟩

theorem exits (p : Port) (v : Word) :
    let w := evolve (init p v) 3
    Delay w 4 ∧ Exit w p := by
  obtain ⟨h,e⟩ := programmed p v
  exact ⟨h.delay4,by have a := h.routed;rw [e] at a;exact a⟩

variable {v : Word}

theorem Root.recurring (r : Root v) (k : Nat) :
    ∃t,k≤t ∧ Pair (evolve v t) true false := by
  let w := evolve v k
  have q : ∃n,Retry (evolve w n) := by
    apply Classical.byContradiction
    intro a
    have b : ∀n,¬Retry (evolve w n) := fun n h => a ⟨n,h⟩
    obtain ⟨m,h⟩ := r.growing (score w+2)
    have l := limited (r.1.always k) b m
    have p := Nat.le_trans (scored (evolve w m)).1 l
    have r := h (k+m) (by omega)
    rw [add] at r
    exact Nat.not_lt_of_ge p r
  obtain ⟨n,b⟩ := q
  obtain ⟨i,_,h⟩ := b.soon
  refine ⟨k+n+i,by omega,?_⟩
  rw [add,add]
  exact h

def Live (v : Word) (k : Nat) : Prop :=
    ∃t,k≤t ∧
      let w := evolve v t
      let i := place v t
      k≤i ∧ 2*i+k<t ∧ k<w.length ∧
      Paint (run (seed v) t) i w ∧
      normal w ∧ Final true w ∧
      Pair w true false ∧ Pair (evolve w 2) false false ∧
      Delay w 4 ∧ Exit w (route w) ∧
      place w 4=shift (route w) ∧
      (evolve w 4).length=w.length+change (route w) ∧
      rewind (evolve w 4) (t+4)=v

theorem Root.live (r : Root v) (k : Nat) : Live v k := by
  obtain ⟨m,h⟩ := r.interior k
  obtain ⟨t,l,b⟩ := r.recurring (m+k)
  obtain ⟨u,g⟩ := h t (by omega)
  have q := width v t
  obtain ⟨p,d,_⟩ := b.action (r.1.always t)
  refine ⟨t,by omega,u,g,by omega,running _ _,r.1.always t,r.2.1.always t,
    b,b.yx,b.delay4,b.routed,p,d,?_⟩
  rw [←add,roundTrip r.1]

theorem live (v : Word) (k : Nat) : Live (load v) k := (root v).live k

end Rule30.WriteChain.Strip
