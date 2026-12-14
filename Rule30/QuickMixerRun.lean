import Rule30.QuickMixerSample
import Rule30.QuickMixerEmit
import Rule30.QuickMixerClear
import Rule30.QuickMixerClock

/-!
Every instruction has exactly 54 ticks. The command rail uses no
information about the running register or right input.
-/
namespace Rule30.Quick.Seven.Mixer
open Decade (packed Rail rewind)

theorem contract (o : Op) {x : Nat} {v : Bool} (h : Good v x) : Contract o v x := by
  cases o
  · exact sample h
  · exact emit h
  · exact clear h

def Ready (r : Rail) (u : Row) :=
  ∃ x v, Good v x ∧ u=packed r x

structure Tick (o : Op) (u : Row) : Prop where
  copy : u 9=u 7
  update : run u 54 7=o.update (u 7) (run u 19 10)
  outputs : ∀ b t, t<54 → ((mark b).fires (run u t) ↔
    o=.emit ∧ u 7=b ∧ t=delay b)

def back (o : Op) (r : Rail) := rewind r o.schedule 0 54

theorem instruction {o : Op} {r : Rail} {u : Row} (h : Ready (back o r) u) :
    Tick o u ∧ Ready r (run u 54) := by
  obtain ⟨x,v,h,rfl⟩ := h
  have s := contract o h
  have a : packed (back o r) x 7=v := (stored h).1
  have w : run (packed (back o r) x) 54=packed r (carry o x) := s.legal.final r
  have c : run (packed (back o r) x) 19 10=sense o x := by
    change run (Decade.start r o.schedule 54 x) 19 10=_
    rw [s.legal.run _ _ (by decide)]
    rfl
  refine ⟨⟨?_,?_,?_⟩,_,_,s.next,w⟩
  · rw [a]
    exact (stored h).2
  · rw [w,a,c]
    exact (stored s.next).1
  intro b t l
  rw [a]
  change (mark b).fires (run (Decade.start r o.schedule 54 x) t) ↔ _
  rw [s.legal.run _ _ (by omega),fires]
  exact s.alarm b t l

def epoch (k : Nat) := 30+54*k
def value (z : Row) (k : Nat) := run z (epoch k) 7
def fresh (z : Row) (k : Nat) := run z (epoch k+19) 10

structure Execution (p : Tape) (z : Row) : Prop where
  startup : ∀ b t, t<30 → ¬ (mark b).fires (run z t)
  active : ∀ k, Tick (p k) (run z (epoch k))

theorem successor (k : Nat) : epoch (k+1)=epoch k+54 := by unfold epoch;omega

theorem Execution.update {p : Tape} {z : Row} (h : Execution p z) (k : Nat) :
    value z (k+1)=(p k).update (value z k) (fresh z k) := by
  rw [value,successor,run_add,value,fresh,run_add z _ 19]
  exact (h.active k).update

theorem Execution.pulse {p : Tape} {z : Row} (h : Execution p z)
    (b : Bool) (k t : Nat) (l : t<54) :
    (mark b).fires (run z (epoch k+t)) ↔ p k=.emit ∧ value z k=b ∧ t=delay b := by
  rw [run_add]
  exact (h.active k).outputs b t l

theorem Execution.exact {p : Tape} {z : Row} (h : Execution p z) (b : Bool) (t : Nat) :
    (mark b).fires (run z t) ↔
    ∃ k, p k=.emit ∧ value z k=b ∧ t=epoch k+delay b := by
  constructor
  · intro y
    have l : 30≤t := Nat.le_of_not_lt (fun a => h.startup b t a y)
    let k := (t-30)/54
    let d := (t-30)%54
    have e : t=epoch k+d := by unfold epoch k d;omega
    rw [e] at y
    obtain ⟨g,r,f⟩ := (h.pulse b k d (by unfold d;omega)).mp y
    exact ⟨k,g,r,by omega⟩
  rintro ⟨k,a,c,rfl⟩
  exact (h.pulse b k _ (by cases b <;> decide)).mpr ⟨a,c,rfl⟩

def setUp (r : Rail) (x : Nat) := packed (prelude r) x

theorem start (r : Rail) {v : Bool} {x : Nat} (g : Lifetime.InBox x (Sampler.rear v 0)) :
    let z := setUp r x
    (∀ b t, t<30 → ¬ (mark b).fires (run z t)) ∧
    run z 30=packed r (Sampler.resume x) ∧
    value z 0=v ∧ Ready r (run z 30) := by
  obtain ⟨l,h,q⟩ := prep g
  have e : run (setUp r x) 30=packed r (Sampler.resume x) := l.final r
  refine ⟨?_,e,?_,_,_,h,e⟩
  · intro j t y
    change ¬ (mark j).fires (run (Decade.start r Sampler.rest 30 x) t)
    rw [l.run _ _ (by omega),fires]
    exact q j _ y
  change run (setUp r x) 30 7=_
  rw [e]
  exact (stored h).1

theorem execute {p : Tape} {r : Nat → Rail} (h : Wired p r)
    {v : Bool} {x : Nat} (g : Lifetime.InBox x (Sampler.rear v 0)) :
    Execution p (setUp (r 0) x) := by
  have s := start (r 0) g
  let z := setUp (r 0) x
  have y (k : Nat) : Ready (r k) (run z (epoch k)) := by
    induction k with
    | zero => exact s.2.2.2
    | succ k ih =>
      rw [h] at ih
      rw [successor,run_add]
      exact (instruction (o:=p k) ih).2
  refine ⟨s.1,?_⟩
  intro k
  have t := y k
  rw [h] at t
  exact (instruction (o:=p k) t).1

end Rule30.Quick.Seven.Mixer
