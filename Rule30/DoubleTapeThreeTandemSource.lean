import Rule30.DoubleTapeThreeTandemBytes
import Rule30.DoubleTapeThreeTandemReroute
import Rule30.TwoMachine

/-!
Two-counter source for the two-section scan. The first mark
inside a pair of instructions is the first written low digit,
before the second low digit. The second mark is the full return
at the station. The saturated final register values are decoded
from the two physical traces, including at the sleeping exit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Machine
open Rule30.Two
open Section (units)
set_option Elab.async false

inductive PC where
  | first | second | third | fourth | sleep | done
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .first => .decX .second .done
  | .second => .decX .third .fourth
  | .third => .decY .fourth .sleep
  | .fourth => .decY .done .sleep
  | .sleep => .decY .sleep .sleep
  | .done => .halt

def delay (q : State) := if q=2 then 9060 else 0
def middle (s : Section) (q : State) := s.amount-(Bank.initialB q).toNat
def Last (s : Section) (q : State) := q=0 ∨ q=2 ∧ 0<s.amount

variable {s : Section} {q : State} {z : Row} {u : Test}

theorem lasts (s : Section) : 9060<s.time := by
  unfold Section.time Section.count
  omega

theorem short (s : Section) (q : State) : delay q<s.time := by
  have := lasts s
  unfold delay
  split <;> omega

theorem Last.choice (a : Last s q) :
    s.next q=if middle s q=0 then 0 else 2 := by
  rw [s.answer]
  rcases a with rfl|⟨rfl,h⟩
  · simp [middle,Bank.initialB]
  simp [middle,Bank.initialB,show s.amount≠0 by omega]
  split <;> split <;> simp <;> omega

theorem Last.result (a : Last s q) (h : s.Trace z q) :
    s.remaining z=middle s q-1 := by
  rw [h.remaining]
  rcases a with rfl|⟨rfl,_⟩
  · rfl
  rw [middle,show (Bank.initialB 2).toNat=1 by rfl,show units 2=2 by rfl]
  omega

def switch (u : Test) (q : State) := run (u.input q) u.x.time
def final (u : Test) (q : State) := run (switch u q) u.y.time
def request (u : Test) (q : State) := Three.read (switch u q)
def result (u : Test) (q : State) := Three.read (final u q)
def X (u : Test) (q : State) := u.x.remaining (u.input q)
def Y (u : Test) (q : State) := u.y.remaining (switch u q)

theorem left (u : Test) (q : State) : u.x.Trace (u.input q) q := (u.execute q).1
theorem ask (u : Test) (q : State) : request u q=u.x.next q := (left u q).report
theorem right (u : Test) (q : State) : u.y.Trace (switch u q) (request u q) := by
  rw [ask]
  exact (u.execute q).2.1
theorem answer (u : Test) (q : State) : result u q=u.y.next (request u q) :=
  (right u q).report

theorem quiet (u : Test) (q : State) (t : Nat) :
    Bank.alarm.fires (run (final u q) t) ↔ t=9292 ∧ result u q=2 := by
  rw [final,switch,←run_add,←run_add,(u.execute q).2.2,answer,Section.clears,ask,Test.date]
  simp

theorem apart (h : result u q≠2) : Y u q=0 := by
  rw [Ne,answer,Section.clears] at h
  rw [Y,(right u q).remaining]
  omega

inductive Rel : Config PC → Row → Prop
  | first (u : Test) : Rel ⟨.first,u.x.amount,u.y.amount⟩ (u.input 2)
  | second {u : Test} {q : State} (h : Last u.x q) :
      Rel ⟨.second,middle u.x q,u.y.amount⟩ (run (u.input q) (delay q))
  | third {u : Test} {q : State} (h : request u q=2) :
      Rel ⟨.third,X u q,u.y.amount⟩ (switch u q)
  | fourth {u : Test} {q : State} (h : Last u.y (request u q)) :
      Rel ⟨.fourth,X u q,middle u.y (request u q)⟩ (run (switch u q) (delay (request u q)))
  | done {u : Test} {q : State} (h : result u q=2) :
      Rel ⟨.done,X u q,Y u q⟩ (final u q)
  | sleep {u : Test} {q : State} (h : result u q≠2) (t : Nat) :
      Rel ⟨.sleep,X u q,Y u q⟩ (run (final u q) t)

private theorem cleared (h : Clear z s.time) (k : Nat) :
    ∀ t<s.time-k, ¬Bank.alarm.fires (run (run z k) t) := by
  intro t lt
  rw [←run_add]
  exact h _ (by omega)

def Advance (c : Config PC) (z : Row) :=
  ∃ t : Nat, 0<t ∧ Rel (Two.step program c) (run z t) ∧ Clear z t

theorem first (u : Test) :
    Advance ⟨.first,u.x.amount,u.y.amount⟩ (u.input 2) := by
  have a := left u 2
  have b := right u 2
  have c := lasts u.x
  by_cases zero : u.x.amount=0
  · have k : request u 2=1 := by rw [ask,Section.answer,zero];rfl
    have e : result u 2=2 := by rw [answer,k,Section.clears];exact Nat.zero_le _
    refine ⟨u.x.time+u.y.time,by omega,?_,a.clear.append b.clear⟩
    have x : X u 2=u.x.amount := by rw [X,a.remaining,zero];rfl
    have y : Y u 2=u.y.amount := by rw [Y,b.remaining,k];rfl
    have r := Rel.done e
    rw [x,y] at r
    simp only [Two.step,program,if_pos zero,run_add]
    exact r
  refine ⟨9060,by decide,?_,fun j lj => a.clear j (by omega)⟩
  simp only [Two.step,program,if_neg zero]
  exact Rel.second (q:=2) (u:=u) (Or.inr ⟨rfl,by omega⟩)

theorem second (h : Last u.x q) :
    Advance ⟨.second,middle u.x q,u.y.amount⟩ (run (u.input q) (delay q)) := by
  have a := left u q
  have e : request u q=if middle u.x q=0 then 0 else 2 := (ask _ _).trans h.choice
  refine ⟨u.x.time-delay q,Nat.sub_pos_of_lt (short _ _),?_,cleared a.clear _⟩
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt (short _ _))]
  have x : X u q=middle u.x q-1 := h.result a
  by_cases zero : middle u.x q=0
  · rw [if_pos zero] at e
    have r := Rel.fourth (u:=u) (q:=q) (Or.inl e)
    rw [x,e,zero,show delay 0=0 by rfl,run,show middle u.y 0=u.y.amount by rfl] at r
    simp only [Two.step,program,if_pos zero]
    rw [zero]
    exact r
  rw [if_neg zero] at e
  have r := Rel.third e
  rw [x] at r
  simp only [Two.step,program,if_neg zero]
  exact r

private theorem third_step (x y : Nat) :
    Two.step program ⟨.third,x,y⟩=if y=0 then ⟨.sleep,x,y⟩ else ⟨.fourth,x,y-1⟩ := rfl
private theorem fourth_step (x y : Nat) :
    Two.step program ⟨.fourth,x,y⟩=if y=0 then ⟨.sleep,x,y⟩ else ⟨.done,x,y-1⟩ := rfl

theorem third (h : request u q=2) :
    Advance ⟨.third,X u q,u.y.amount⟩ (switch u q) := by
  have a := right u q
  have b := lasts u.y
  by_cases zero : u.y.amount=0
  · have e : result u q≠2 := by rw [Ne,answer,h,Section.clears,zero];decide
    refine ⟨u.y.time,by omega,?_,a.clear⟩
    have r := Rel.sleep e 0
    rw [apart e,run] at r
    rw [third_step,if_pos zero]
    rw [zero]
    exact r
  refine ⟨9060,by decide,?_,fun j lj => a.clear j (by omega)⟩
  have r := Rel.fourth (u:=u) (q:=q) (Or.inr ⟨h,by omega⟩)
  rw [h] at r
  rw [third_step,if_neg zero]
  exact r

theorem fourth (h : Last u.y (request u q)) :
    Advance ⟨.fourth,X u q,middle u.y (request u q)⟩
      (run (switch u q) (delay (request u q))) := by
  have a := right u q
  have e : result u q=if middle u.y (request u q)=0 then 0 else 2 := (answer _ _).trans h.choice
  refine ⟨u.y.time-delay (request u q),Nat.sub_pos_of_lt (short _ _),?_,cleared a.clear _⟩
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt (short _ _))]
  have y : Y u q=middle u.y (request u q)-1 := h.result a
  by_cases zero : middle u.y (request u q)=0
  · rw [if_pos zero] at e
    have r := Rel.sleep (u:=u) (q:=q) (by rw [e];decide) 0
    rw [y,zero,run] at r
    rw [fourth_step,if_pos zero]
    rw [zero]
    exact r
  rw [if_neg zero] at e
  have r := Rel.done e
  rw [y] at r
  rw [fourth_step,if_neg zero]
  exact r

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Machine
