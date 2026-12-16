import Rule30.ForwardLoomSpindleCircuitAlarm

/-! Single-site intervention at the published intermediate result.
The original 111 run alarms. Raising just that bit enters exactly
the quiet 011 route before the final NAND has loaded its operands. -/
namespace Rule30.ForwardLoom.Spindle.Circuit
open HiddenTile.Holly (data)
open HiddenTile.Holly.Home.Nine hiding delay
open Bobbin (stride high)
open Pins (delay)

def contact := delay+stride*7
def positive : Slots := ⟨true,true,true⟩
def negative : Slots := ⟨false,true,true⟩
def edited (x : Row) (t : Nat) :=
  if t<contact then run x t else run (high (run x contact)) (t-contact)
def readsEdit (x : Row) (t : Nat) := ∀j,j<4096 → edited x (t+j) sensor=beat 0 j

variable {x y : Row}

theorem publish (g : Prepared x 0 positive) :
    let z := run x contact
    z 7=false ∧ Aligned (high z) (control 0) 49 0 ∧ ∀j,j≠7 → high z j=z j := by
  have v := g.start.atBlock (show 7≤steps 0 by decide)
  have u : Aligned (run x contact) (control 0) 49 3 := by
    rw [contact,run_add]
    exact v
  generalize run x contact=z at *
  refine ⟨(u.word 7 (by decide)).symm,?_,Bobbin.one _⟩
  constructor
  · intro j l
    rw [Bobbin.one _ _ (by omega),u.base _ l]
  intro j h
  change j<8 at h
  have e : ∀r : Fin 8,(data 0).testBit r.val=
      (if (0:Int)+↑r.val=7 then true else (data 3).testBit r.val) := by decide
  rw [Bobbin.high,e ⟨j,h⟩,u.word j (by change j<10;omega)]

theorem same (g : Prepared x 0 positive) (h : Prepared y 0 negative) (t : Nat) :
    run (high (run x contact)) t sensor=run y (contact+t) sensor ∧
    (detector.fires (run (high (run x contact)) t) ↔ detector.fires (run y (contact+t))) := by
  have l : Aligned (run y contact) (control 0) 49 0 := by
    rw [contact,run_add]
    exact h.start.atBlock (show 7≤steps 0 by decide)
  rw [run_add]
  exact ⟨Seven.commonTrace (publish g).2.1 l _,Seven.commonDetector (publish g).2.1 l _⟩

theorem silent (h : Prepared y 0 negative) (t : Nat) :
    ¬found y t ∧ ¬detector.fires (run y t) := by
  apply h.never
  rw [h.inputs.1,h.inputs.2]
  rfl

theorem natural (g : Prepared x 0 positive) : Retry.First x 1266578 := by
  have h : nand (answer x 0) (operand x 0)=true := by rw [g.inputs.1,g.inputs.2];rfl
  have q := g.first h
  rw [g.inputs.1,g.inputs.2] at q
  exact q

theorem agrees (g : Prepared x 0 positive) (h : Prepared y 0 negative)
    (t : Nat) (l : delay≤t) : edited x t sensor=run y t sensor := by
  rw [edited]
  split
  · rename_i z
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [run_add,run_add y]
    apply Aligned.trace g.start h.start
    intro m e
    have a : m<7*steps 0 := by
      unfold contact stride at z
      unfold period at e
      unfold steps
      omega
    rw [control,if_pos a]
    exact iff_of_false (fun u => (Nat.ne_of_lt (quiet _ _)) u.1)
      (fun u => (Nat.ne_of_lt (quiet _ _)) u.1)
  rename_i z
  rw [(same g h _).1,Nat.add_sub_of_le (Nat.le_of_not_lt z)]

theorem veto (g : Prepared x 0 positive) (t : Nat) :
    ¬readsEdit x t ∧ ¬detector.fires (edited x t) := by
  have h := raw 0 negative
  constructor
  · intro r
    by_cases l : delay≤t
    · apply (silent h t).1
      intro j b
      rw [←agrees g h _ (by omega)]
      exact r j b
    apply (Pins.Ready.early g (Nat.lt_of_not_ge l)).1
    intro j b
    have q := r j b
    rw [edited,if_pos (by unfold contact stride;omega)] at q
    exact q
  rw [edited]
  split
  · rename_i l
    exact (g.early (by unfold contact at l;unfold Chain.time steps stride;unfold stride at l;omega)).2
  rw [(same g h _).2]
  exact (silent h _).2

end Rule30.ForwardLoom.Spindle.Circuit
