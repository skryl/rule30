import Rule30.Period20MemoryMark

/-! Exact local visit signals on two infinite families of Rule 30 runs. The observer can use the same window on every tick without tracking a phase. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

variable {x : Row} {long b go : Bool}

theorem Loaded.markWithin (h : Loaded x b go long.toNat) (t : Nat) (l : t<spacing long) :
    marked long (frame x t) ↔ go=true ∧ t=stamp long := by
  let z := literal (fun _ => false) false go long.toNat
  have e : ∀j≥(20:Int),x j=z j := by
    intro j g
    rw [h j (by omega),common b go _ _ g]
    exact (loaded _ _ _ _ j (by omega)).symm
  rw [←scanned _ _ _ l]
  change marked long (frame x t) ↔ marked long (frame z t)
  constructor <;> intro a i v
  · rw [←Ruler.same e t _ (by omega)]
    exact a i v
  rw [Ruler.same e t _ (by omega)]
  exact a i v

theorem positive (long : Bool) : 0<spacing long ∧ stamp long<spacing long := by
  cases long <;> decide

theorem Loaded.beacon (h : Loaded x b go long.toNat) (t : Nat) :
    marked long (frame x t) ↔ go=true ∧ t%spacing long=stamp long := by
  have p := (h.visits (t/spacing long)).1
  have e := p.markWithin (t%spacing long) (Nat.mod_lt _ (positive long).1)
  rwa [←Ruler.add,visit,Nat.mul_comm,Nat.div_add_mod] at e

theorem Loaded.emits (h : Loaded x b go long.toNat) (n : Nat) :
    marked long (frame x (visit long n+stamp long)) ↔ go=true := by
  have e := (h.visits n).1.markWithin _ (positive long).2
  rw [Ruler.add,e]
  simp

theorem Loaded.signalledRead (h : Loaded x b true false.toNat) (n : Nat) :
    let t := visit false n+5
    marked false (frame x t) ∧ frame x t 19=(!frame x (visit false n) 19) := by
  refine ⟨(h.emits n).2 rfl,?_⟩
  dsimp only
  rw [h.sample n,(h.visits n).1 19 (by decide),storage,Bool.not_not]

end Rule30.Period20.Memory
