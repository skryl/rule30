import Rule30.TwoExpandSignalTurn

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Stop

def Rings (q : Bool) (k t : Nat) := k≤t ∧ (t-k)%17=0 ∧ q=true

def Ends (x : Row) (q : Bool) (k : Nat) := ∀ t,
  ¬alarm.fires (run x t) ∧ (bell.fires (run x t) ↔ Rings q k t)

theorem ends_step {j : Nat} {q : Bool}
    (h : ∀ t, t<j → ¬alarm.fires (run x t) ∧ ¬bell.fires (run x t))
    (a : Ends (run x j) q k) : Ends x q (j+k) := by
  intro t
  by_cases l : t<j
  · exact ⟨(h t l).1,iff_of_false (h t l).2 (fun p => by have := p.1;omega)⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [run_add]
  exact ⟨(a i).1,(a i).2.trans (by simp [Rings,show j+i-(j+k)=i-k by omega])⟩

structure Switch where
  first : Mode
  last : Bool

def Switch.tape (s : Switch) :=
  (cmd s.first).load ((cmd (endpoint s.last)).load destination)

def Switch.value (s : Switch) (b : Bool) :=
  (cmd (endpoint s.last)).act ((cmd s.first).act b)

def Switch.time (s : Switch) := (cmd s.first).ticks+177

theorem two_end (s : Switch) (h : Live x 0 b s.tape) :
    Ends x (s.value b) s.time := by
  apply ends_step
  · intro t l
    have f := test_end h (command_ok (command_ok dest_ok (endpoint s.last)) s.first)
      (penultimate s.first s.last) l (by cases s.first <;> decide)
    exact ⟨f.1,fun q => by have := f.2 q;omega⟩
  rw [Switch.tape] at h
  have u := h.next
  apply ends_step (k:=0) (j:=177) (terminal u)
  have p := u.next
  rw [show (cmd (endpoint s.last)).ticks=177 by cases s.last <;> rfl] at p
  intro t
  refine ⟨shut p _,?_⟩
  rw [permanent p]
  simp [Rings,Switch.value]

def landing (s : Switch) := (cmd .hold).load s.tape

theorem land (s : Switch) (h : Live x 0 b (landing s)) :
    Ends x (s.value b) (179+s.time) := by
  apply ends_step
  · intro t l
    have u := pulse (a:=.hold) (d:=s.first) (c:=endpoint s.last)
      (y:=destination) h t l
    exact ⟨fun v => by have e := (u.mp v).2.1;contradiction,
      quiet (a:=.hold) (d:=s.first) (c:=endpoint s.last) (y:=destination) h t l⟩
  rw [landing] at h
  have u := h.next
  rw [show (cmd .hold).act b=b from Gate.holds _] at u
  exact two_end s u

def route (u v : Bool) : Switch :=
  match u,v with
  | true,true => ⟨.set,false⟩
  | false,false => ⟨.set,true⟩
  | true,false => ⟨.flip,true⟩
  | false,true => ⟨.hold,true⟩

theorem truth (u v b : Bool) : (route u v).value b=if b then u else v := by
  cases u <;> cases v <;> cases b <;> rfl

end Stop

end Rule30.Two.Expand.Signal
