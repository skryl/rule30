import Rule30.ForwardLoomSpindleCircuitRun

/-! A stationary cascade, including raw input loading, the quiet
handoffs, the physical final NAND alarm and the live alternative.
The number of intermediate evaluations is independent of all data. -/
namespace Rule30.ForwardLoom.Spindle.Circuit
open HiddenTile.Holly.Home.Nine (found detector)
open Bobbin (stride)
open Pins (delay)
open Chain (foundAt ring time)

def row (n : Nat) (s : Slots) := Pins.board (control n) s
def Prepared (x : Row) (n : Nat) (s : Slots) := Pins.Ready x (control n) s
def operand (x : Row) (n : Nat) := run x (delay+stride*(7*n)) 7
def answer (x : Row) (n : Nat) := run x (delay+stride*(7*n+7)) 7

variable {x : Row} {s : Slots} {n k t : Nat}

theorem raw (n : Nat) (s : Slots) : Prepared (row n s) n s := Pins.ready _ _

theorem common (n : Nat) (s v : Slots) (j : Int) (a : j≠36) (b : j≠30) (c : j≠31) :
    row n s j=row n v j := Pins.independent _ _ _ _ a b c

theorem periodic (n : Nat) :
    ∃a w,0<w ∧ ∀s,HiddenTile.Birch.Exterior (row n s) a w := by
  obtain ⟨a,w,l,q⟩ := Pins.Ready.periodic (raw n low) (repeats _)
  refine ⟨a,w,l,fun s j => ?_⟩
  rw [common n s low _ (by omega) (by omega) (by omega),q j,
    common n s low _ (by omega) (by omega) (by omega)]

theorem Prepared.start (g : Prepared x n s) : Run (run x delay) n s := Pins.Ready.arrival g

theorem Prepared.early (g : Prepared x n s) (l : t<time (steps n)) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  by_cases q : t<delay
  · exact Pins.Ready.early g q
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  rw [foundAt,run_add]
  exact g.start.early (by unfold time at l;omega)

theorem Prepared.inputs (g : Prepared x n s) :
    answer x n=nand (stage s n).a (stage s n).b ∧ operand x n=(stage s n).c := by
  have e (j : Nat) : run x (delay+stride*j) 7=(observe (run x delay) j).c := by
    rw [run_add];rfl
  rw [answer,operand,e,e,(g.start.output (Nat.le_refl _)).1,g.start.stage (Nat.le_refl _)]
  exact ⟨rfl,rfl⟩

theorem Prepared.consumer (g : Prepared x n s) :
    Nand.Loaded (run x (time (steps n))) (answer x n) (operand x n) := by
  rw [time,run_add,answer,operand,run_add,run_add x]
  exact g.start.actual

theorem Prepared.alarm (g : Prepared x n s) (t : Nat) :
    (found x t ↔ ring (steps n) (answer x n) (operand x n) t) ∧
    (detector.fires (run x t) ↔ ring (steps n) (answer x n) (operand x n) t) := by
  by_cases q : t<time (steps n)
  · have r : ¬ring (steps n) (answer x n) (operand x n) t := by rintro ⟨v,w,_⟩;omega
    exact ⟨iff_of_false (g.early q).1 r,iff_of_false (g.early q).2 r⟩
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  have u := g.consumer.alarm v
  rw [foundAt,run_add,u.1,u.2,ring]
  simp

theorem Prepared.first (g : Prepared x n s)
    (h : nand (answer x n) (operand x n)=true) :
    Retry.First x (time (steps n)+Nand.stamp (answer x n) (operand x n)) := by
  have r := g.consumer.first h
  refine ⟨(foundAt _ _ _).mpr r.1,by rw [run_add];exact r.2.1,fun t l => ?_⟩
  by_cases q : t<time (steps n)
  · exact g.early q
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  rw [foundAt,run_add]
  exact r.2.2 _ (by omega)

theorem Prepared.direct (g : Prepared x 0 s) (k : Nat) :
    detector.fires (run x (time (steps 0)+(stride*k+952))) ↔
      nand (nand s.a s.b) s.c=true ∧ Nand.due (nand s.a s.b) s.c≤k := by
  rw [run_add,g.consumer.nand,g.inputs.1,g.inputs.2,stage]
  rfl

theorem Prepared.never (g : Prepared x n s)
    (h : nand (answer x n) (operand x n)=false) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  by_cases q : t<time (steps n)
  · exact g.early q
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  have u := g.consumer
  have a : answer x n=true ∧ operand x n=true := by simpa [nand] using h
  rw [a.1,a.2] at u
  rw [foundAt,run_add]
  exact u.never _

end Rule30.ForwardLoom.Spindle.Circuit
