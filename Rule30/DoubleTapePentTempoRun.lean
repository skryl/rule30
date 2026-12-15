import Rule30.DoubleTapePentTempoGap
import Rule30.DoubleTapePentFlashCode

/-!
Any mixture of passes through cost forty is readable without a clock.
The 205 detector words never confuse an output or its cost.
This includes the entire continuation of a terminated finite input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tempo
open Flash
set_option Elab.async false

def Allowed (k : Nat) := k≤40
def Mixed (p : Stream) := ∀ i,Allowed (p i).device.cost
def stamp (p : Stream) (i : Nat) := Stream.clock p i+elapsed (p i).device.cost

variable {p : Stream} {x : Row} {s q : State} {i k m t n : Nat}

def center (p : Stream) (i : Nat) := stamp p i+6*(p i).device.cost

theorem Mixed.bounds (h : Mixed p) (i : Nat) :
    Stream.clock p i+988≤center p i ∧ center p i≤Stream.clock p i+1748 ∧
    Stream.clock p (i+1)≤center p i+7008 ∧
    center p (i+1)≤center p i+8756 := by
  unfold center stamp elapsed
  rw [Stream.clock,Loop.period]
  have a := h i
  have b := h (i+1)
  unfold Allowed at a b
  omega

theorem current (p : Stream) (t : Nat) :
    ∃ i,Stream.clock p i≤t ∧ t<Stream.clock p (i+1) := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,by rw [Stream.clock,Stream.clock,Nat.zero_add];exact (p 0).positive⟩
  | succ t ih =>
    obtain ⟨i,l,m⟩ := ih
    by_cases a : t+1<Stream.clock p (i+1)
    · exact ⟨i,by omega,a⟩
    refine ⟨i+1,by omega,?_⟩
    rw [Stream.clock]
    have := (p (i+1)).positive
    omega

theorem Mixed.nearby (h : Mixed p) (z : Allowed m) (t : Nat) :
    ∃ i,center p i≤t+6*m+4379 ∧ t+6*m≤center p i+4379 ∧ Stream.clock p i≤t+3456 := by
  obtain ⟨i,l,r⟩ := current p t
  have a := h.bounds i
  by_cases b : t+6*m≤center p i+4379
  · exact ⟨i,by omega,b,by omega⟩
  have c := h.bounds (i+1)
  unfold Allowed at z
  exact ⟨i+1,by omega,by omega,by omega⟩

theorem mark (p : Stream) (s : State) (i : Nat) :
    Seen (p i).device.cost (run (Stream.input p s) (stamp p i)) (Stream.state p s (i+1)) := by
  have a := (Stream.execute p s i).1
  rw [stamp,run_add,Stream.state]
  exact emitted a.prepared a.2 rfl

theorem display (p : Stream) (s : State) (lt : i<n) :
    Seen (p i).device.cost (run (Flash.input p n s) (stamp p i)) (Stream.state p s (i+1)) := by
  have a := prepared p n s (Nat.le_of_lt lt)
  rw [stamp,run_add,Stream.state]
  exact emitted (a.current lt) a.2 rfl

private theorem read {r : State}
    (a : Seen (p i).device.cost (run x (stamp p i)) r)
    (h : Mixed p) (z : Allowed m) (lo : center p i≤t+6*m+4379) (hi : t+6*m≤center p i+4379)
    (b : (alarm m q).fires (run x t)) :
    (p i).device.cost=m ∧ t=stamp p i ∧ r=q := by
  unfold center at lo hi
  by_cases e : (p i).device.cost=m
  · subst m
    exact ⟨rfl,(a.window (by omega) (by omega)).mp b⟩
  exact False.elim (quiet a (h i) z e (by omega) (by omega) b)

theorem live (h : Mixed p) (z : Allowed m) (s q : State) (t : Nat) :
    (alarm m q).fires (run (Stream.input p s) t) ↔
      ∃ i,(p i).device.cost=m ∧ t=stamp p i ∧ Stream.state p s (i+1)=q := by
  constructor
  · intro a
    obtain ⟨i,l,b,w⟩ := h.nearby z t
    exact ⟨i,read (mark p s i) h z l b a⟩
  rintro ⟨i,rfl,rfl,e⟩
  exact (mark p s i).read.mpr e

theorem report (h : Mixed p) (z : Allowed m) (n : Nat) (s q : State) (t : Nat) :
    (alarm m q).fires (run (Flash.input p n s) t) ↔
      ∃ i,i<n ∧ (p i).device.cost=m ∧ t=stamp p i ∧ Stream.state p s (i+1)=q := by
  constructor
  · intro a
    obtain ⟨i,l,b,w⟩ := h.nearby z t
    by_cases lt : i<n
    · exact ⟨i,lt,read (display p s lt) h z l b a⟩
    have e := Stream.later p n (i-n)
    rw [Nat.add_sub_of_le (by omega)] at e
    exact False.elim (exclude (t:=t) (terminal p n s) (by omega) a)
  rintro ⟨i,l,rfl,rfl,e⟩
  exact (display p s l).read.mpr e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tempo
