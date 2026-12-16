import Rule30.QueueDialDualShift

/-! Both clock pulses are present for every input. Only the
raw head site decides which one is taken. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
open Vote (Bits)
open Ruler (frame)

variable (v : Bits)

theorem normal :
    let x := frame (earlyRow v) delay
    Solo.strobe (earlyRow v)=true ∧ late (earlyRow v)=false ∧
    Solo.strobe x=false ∧ late x=true ∧
    earlyRow v 35=v.c ∧ x 35=v.c := by
  obtain ⟨l,u⟩ := dates v
  have q : frame (earlyRow v) delay=frame (Solo.row v) (date v) := by
    rw [earlyRow,←Ruler.add,date]
  dsimp only
  rw [q]
  have z := (later v (date v)).mpr (Nat.mod_eq_of_lt u)
  refine ⟨(firstPair v).1,(firstPair v).2.1,?_,z,route v _ (Solo.first v).1,(raw v _ z).2.2.2⟩
  rw [←Bool.not_eq_true,Solo.select,Nat.mod_eq_of_lt u]
  omega

theorem physical :
    let x := Solo.encoding.row (Tri.tape v)
    x=(Solo.clock v).x ∧ Binary.Loaded (Solo.clock v) Tri.machine ∧
    (∀t,Solo.strobe (frame x t)=true ↔ t%Common.cycle=Solo.date v) ∧
    (∀t,late (frame x t)=true ↔ t%Common.cycle=Solo.date v+delay) ∧
    (∀t,strobe (frame x t)=true ↔ t%Common.cycle=
      (Solo.clock v).P*Binary.elapsed Tri.machine (Tri.tape v) (Branch.command v)) ∧
    ((∃t,alarm (frame x t)=true) ↔ Halts CTS.next CTS.halted (Tri.start v)) := by
  dsimp only
  rw [Solo.placed,Branch.dateLive]
  exact ⟨(Solo.fixed v).1.symm,Solo.loaded v,Solo.select v,later v,select v,reports v⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
