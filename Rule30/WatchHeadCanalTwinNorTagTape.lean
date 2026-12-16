import Rule30.WatchHeadCanalTwinNorTagSignal

/-! Tape equality is simultaneous with the first local alarm.
All three productive orbits display every command forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Tag
open Rule30.CyclicScan.Twin (Bits)
open Meter.Thirteen
set_option Elab.async false

def Aligned (y : Nat → Row) (p : Two.Data) :=
  ∀k,Cycle.Covers p k → readAt y k=(Cycle.current p k).tape

def Terminal (y : Nat → Row) (p : Two.Data) :=
  Aligned y p ∧ ((∃t,Cycle.alarm y t) ↔ Cycle.halt p) ∧
  (¬Cycle.halt p → Link.Quiet y) ∧
  (Cycle.halt p → FirstAt (fun k => CTS.halted (Cycle.current p k)) 11 ∧
    Cycle.Miss y (time 11))

variable {x : Row} {z : Bits} {k : Nat}

theorem positive (z : Bits) : Two.positive (input z)=accepts z := by
  rcases z with ⟨a,b⟩;cases a <;> cases b <;> rfl

theorem outcome (z : Bits) : Cycle.halt (input z) ↔ accepts z=true := by
  rw [Cycle.outcome,positive]

theorem continuing (h : Ready x 0 z) (a : accepts z=false) (e : 8≤k) :
    readAt (run x) k=(Cycle.current (input z) k).tape := by
  let j := (k-8)/3
  have p : Two.positive (input z)=false := by rw [positive,a]
  obtain ⟨v,w,b⟩ := Cycle.cycle p j
  obtain ⟨r,s,u,_⟩ := Cycle.clock j
  obtain ⟨c,d,f⟩ := (live h a).1 (j+5)
  simp only [show Cycle.date (j+5)=65+Cycle.date j by unfold Cycle.date;omega,
    Nat.add_assoc,Nat.add_assoc 65 (Cycle.date j) 12] at c d f
  rw [readAt,time,if_neg (by omega),display,if_neg (by omega)]
  have l : k=Cycle.turn j ∨ k=Cycle.turn j+1 ∨ k=Cycle.turn j+2 := by
    unfold Cycle.turn j;omega
  rcases l with m|m|m
  · rw [m,v,r,show (Cycle.turn j-8)%3=0 by unfold Cycle.turn;omega]
    exact c
  · rw [m,w,s,show (Cycle.turn j+1-8)%3=1 by unfold Cycle.turn;omega]
    exact d
  rw [m,b,u,show (Cycle.turn j+2-8)%3=2 by unfold Cycle.turn;omega]
  exact f

theorem draining (h : Ready x 0 z) (a : accepts z=true) (s : 8≤k) (l : k≤11) :
    readAt (run x) k=(Cycle.current (input z) k).tape := by
  have p : input z=(true,true) := by
    rcases z with ⟨u,v⟩;cases u <;> cases v <;> first | rfl | contradiction
  rw [p]
  have r (y : Nat → Row) (s : Link.Stop y 5) :
      readAt y 8=Cycle.pair ∧ readAt y 9=Cycle.solo ∧
        readAt y 10=[false] ∧ readAt y 11=[] := s
  obtain ⟨v,w,g,b⟩ := r _ (trip h a).2.1
  have u : k=8 ∨ k=9 ∨ k=10 ∨ k=11 := by omega
  rcases u with rfl|rfl|rfl|rfl
  · rw [Cycle.terminal.1];exact v
  · rw [Cycle.terminal.2.1];exact w
  · rw [Cycle.terminal.2.2.1];exact g
  rw [Cycle.terminal.2.2.2];exact b

theorem aligned (h : Ready x 0 z) : Aligned (run x) (input z) := by
  intro k e
  by_cases l : k<8
  · exact early h l
  cases a : accepts z
  · exact continuing h a (by omega)
  exact draining h a (by omega) (e.resolve_right (by rw [positive,a];decide))

theorem localResult (h : Ready x 0 z) : Terminal (run x) (input z) := by
  refine ⟨aligned h,?_,?_,?_⟩
  · rw [outcome]
    cases a : accepts z
    · exact iff_of_false (fun ⟨t,e⟩ => (live h a).2.2 t e) Bool.false_ne_true
    exact iff_of_true ⟨_,(trip h a).2.2.2.2.2.2.2.1⟩ rfl
  · intro g
    exact live h (Bool.eq_false_iff.mpr fun e => g ((outcome _).mpr e))
  intro g
  have q := (outcome z).mp g
  have p : input z=(true,true) := by
    rcases z with ⟨u,v⟩;cases u <;> cases v <;> first | rfl | contradiction
  rw [p]
  exact ⟨⟨Cycle.terminal.2.2.2,Cycle.early _⟩,(trip h q).2.2.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Tag
