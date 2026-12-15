import Rule30.DoubleTapeQuadWatchRead

/-!
Each marked transformation uses three full tables. The first
permutes the selected input to zero. The middle command enables
or disables the alarm. The last undoes both permutations and
applies the requested transformation. Neither outside table can
equal the checked table.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch
set_option Elab.async false

structure Test where
  enabled : Bool
  target : State
  next : Map

def pre (z : State) (c : Bool) (s : State) : State :=
  let k := if c then (3:State) else 2
  if s-z=1 then k else if s-z=k then 1 else s-z

def unpre (z : State) (c : Bool) (s : State) := pre 0 c s+z
def arm (b : Bool) (s : State) := if b then s else 3-s

def Test.choice (p : Test) := decide (∀ s,p.next s=arm p.enabled (pre p.target false s))
def Test.first (p : Test) := pre p.target p.choice
def Test.second (p : Test) := arm p.enabled
def Test.last (p : Test) (s : State) := p.next (unpre p.target p.choice (p.second s))

theorem selected (z : State) (c : Bool) (s : State) : pre z c s=0 ↔ s=z :=
  by decide +revert +kernel

theorem varying (z : State) (b : Bool) :
    ¬∀ s,arm b (pre z false s)=arm b (pre z true s) := by decide +revert +kernel

theorem Test.applied (p : Test) (s : State) : p.last (p.second (p.first s))=p.next s := by
  have e (z : State) (b c : Bool) (q : State) :
      unpre z c (arm b (arm b (pre z c q)))=q := by decide +revert +kernel
  rw [Test.last,Test.first,Test.second,e]

theorem Test.armed (p : Test) : p.second=id ↔ p.enabled=true := by
  unfold Test.second
  cases p.enabled
  · exact iff_of_false (fun h => absurd (congrFun h 0) (by decide)) (by decide)
  exact iff_of_true rfl rfl

theorem Test.off (p : Test) : p.first≠id ∧ p.last≠id := by
  constructor
  · intro h
    have e (z : State) (c : Bool) : ¬∀ s, pre z c s=s := by decide +revert +kernel
    exact e p.target p.choice (congrFun h)
  intro h
  have eq (s : State) : p.next s=arm p.enabled (pre p.target p.choice s) := by
    have g := p.applied s
    rw [h] at g
    exact g.symm
  cases c : p.choice with
  | false =>
    rw [Test.choice,decide_eq_false_iff_not] at c
    exact c (by intro s;rw [eq];congr 2;exact (show p.choice=false by
      rw [Test.choice,decide_eq_false_iff_not];exact c))
  | true =>
    have clock := c
    rw [Test.choice,decide_eq_true_eq] at clock
    apply varying p.target p.enabled
    intro s
    have w := eq s
    rw [c] at w
    exact (clock s).symm.trans w

abbrev Program := Nat → Test
def load (p : Program) : Script := fun i =>
  let a := p (i/3)
  if i%3=0 then a.first else if i%3=1 then a.second else a.last

def input (p : Program) (s : State) := row (load p) s
def current (p : Program) (s : State) : Nat → State
  | 0 => s
  | i+1 => (p i).next (current p s i)

theorem load0 (p : Program) (i : Nat) : load p (3*i)=(p i).first := by
  rw [load,show 3*i%3=0 by omega,show 3*i/3=i by omega,if_pos rfl]

theorem load1 (p : Program) (i : Nat) : load p (3*i+1)=(p i).second := by
  rw [load,show (3*i+1)%3=1 by omega,show (3*i+1)/3=i by omega,if_neg (by decide),if_pos rfl]

theorem load2 (p : Program) (i : Nat) : load p (3*i+2)=(p i).last := by
  rw [load,show (3*i+2)%3=2 by omega,show (3*i+2)/3=i by omega,if_neg (by decide),
    if_neg (by decide)]

theorem reached (p : Program) (s : State) (i : Nat) :
    state (load p) s (3*i)=current p s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 3*(i+1)=3*i+2+1 by omega,step,step,step,load2,load1,load0,ih,
      Test.applied,current]

theorem raw (p : Program) (s : State) (i : Nat) :
    Mode (run (input p s) (9990*i)) (current p s i) := by
  rw [show 9990*i=3330*(3*i) by omega,←reached]
  exact (at_slot _ _ _).2

def detector := alarm id

theorem report (p : Program) (s : State) (t : Nat) :
    detector.fires (run (input p s) t) ↔
      ∃ i,t=9990*i+3330 ∧ (p i).enabled=true ∧ current p s i=(p i).target := by
  rw [input,detector,all_ticks]
  constructor
  · rintro ⟨k,rfl,e,q⟩
    let i := k/3
    rcases (by unfold i;omega : k=3*i ∨ k=3*i+1 ∨ k=3*i+2) with l|l|l
    · rw [l,load0] at e
      exact ((p i).off.1 e).elim
    · rw [l,load1,Test.armed] at e
      rw [l,step,reached,load0,Test.first,selected] at q
      exact ⟨i,by omega,e,q⟩
    rw [l,load2] at e
    exact ((p i).off.2 e).elim
  rintro ⟨i,rfl,e,q⟩
  refine ⟨3*i+1,by omega,?_,?_⟩
  · rw [load1,Test.armed,e]
  rw [step,reached,load0,Test.first,selected,q]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch
