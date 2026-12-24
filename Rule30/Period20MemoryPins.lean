import Rule30.Period20MemoryGate

/-! The reader works on one literal storage bit and one literal trigger. The entire line to their west is free for other data. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

/-- The western payload y can be any row. -/
def literal (y : Row) (b go : Bool) (k : Nat) : Row := fun j =>
  if j<19 then y j else if j=19 then !b else seed false go k j

def Loaded (x : Row) (b go : Bool) (k : Nat) : Prop :=
  ∀j≥(19:Int),x j=seed b go k j

variable {x : Row} {b go : Bool} {k : Nat}

theorem storage (b go : Bool) (k : Nat) : seed b go k 19=(!b) := by
  rw [seed,if_neg (by unfold pos;omega : ¬(go=true ∧ (19:Int)=pos k))]
  cases b <;> decide +kernel

theorem common (b go : Bool) (k : Nat) (j : Int) (l : 20≤j) :
    seed b go k j=seed false go k j := by
  unfold seed
  split
  · rfl
  cases b
  · rfl
  by_cases h : 27≤j
  · rw [high _ _ h,high _ _ h]
    change east 10 j=east 0 j
    unfold east
    rw [show (j-27-2*↑(10:Nat))%5=(j-27-2*↑(0:Nat))%5 by omega]
  have e : ∀i : Fin 7,row 10 (20+↑i.val)=row 0 (20+↑i.val) := by decide +kernel
  have q := e ⟨(j-20).toNat,by omega⟩
  dsimp only at q
  rwa [show 20+↑(j-20).toNat=j by omega] at q

theorem loaded (y : Row) (b go : Bool) (k : Nat) : Loaded (literal y b go k) b go k := by
  intro j l
  rw [literal,if_neg (by omega : ¬j<19)]
  split
  next h => rw [h,storage]
  exact (common b go k j (by omega)).symm

theorem literalBit (y : Row) (go : Bool) (k : Nat) (j : Int) :
    literal y false go k j≠literal y true go k j ↔ j=19 := by
  by_cases e : j=19 <;> simp [literal,e]

theorem literalPin (y : Row) (b : Bool) (k : Nat) (j : Int) :
    literal y b true k j≠literal y b false k j ↔ j=pos k := by
  by_cases e : 19≤j
  · rw [loaded y b true k j e,loaded y b false k j e,pin]
  have u : j<19 := by omega
  simp [literal,u,show j≠pos k by unfold pos;omega]

theorem Loaded.code (h : Loaded x b go k) (t : Nat) (i : Fin 4) :
    appears (frame x t) i ↔ appears (frame (seed b go k) t) i := by
  constructor <;> intro a r l
  · rw [←Ruler.same h t _ (by omega)]
    exact a r l
  rw [Ruler.same h t _ (by omega)]
  exact a r l

theorem Loaded.event (h : Loaded x b go k) (t : Nat) :
    sees (frame x t) ↔ sees (frame (seed b go k) t) := exists_congr (h.code t)

theorem Loaded.reply (h : Loaded x b go k) (t : Nat) (i : Fin 4) :
    First x t i ↔ go=true ∧ t=15*k+5 ∧ i=answer b k := by
  rw [←response]
  simp only [First,h.code,h.event]

theorem Loaded.present (h : Loaded x b go k) :
    (∃t,sees (frame x t)) ↔ go=true := by
  rw [←Rule30.Period20.Memory.present b go k]
  exact exists_congr h.event

theorem Loaded.gate {a : Bool} {n : Nat} (h : Loaded x b go (delay a n)) :
    let t := 15*delay a n+6
    frame x t 19=(!b) ∧ frame x t 20=a ∧ frame x t 21=(go && !a) ∧
      frame x (t+1) 19=((!b) ^^ (a || go)) := by
  dsimp only
  rw [Ruler.same h _ _ (by decide),Ruler.same h _ _ (by decide),
    Ruler.same h _ _ (by decide),Ruler.same h _ _ (by decide)]
  exact Rule30.Period20.Memory.gate b go a n

end Rule30.Period20.Memory
