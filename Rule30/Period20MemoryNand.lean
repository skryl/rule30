import Rule30.Period20MemoryZero

/-! The current two-bit value supplies a NAND result directly to a neighboring target, on every visit, with no intervention or reset. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def bits (z s : Bool) := 2*z.toNat+s.toNat

theorem twoCells (x : Row) : Payload x 2 (bits (x 17) (x 16)) := by
  have a : ∀z s : Bool,(bits z s).testBit 0=s ∧ (bits z s).testBit 1=z := by decide
  intro i l
  change i<2 at l
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact (a _ _).1.symm
  exact (a _ _).2.symm

theorem nandTable : ∀y z s : Bool,
    let w := sweep (2+width 1) (2^2*loadedWord true false true y+bits z s%2^2) 21
    w.testBit 0=(s ^^ !(z && y)) := by decide +kernel

theorem triggerTable : ∀b y z s : Bool,
    let w := sweep (2+width 1) (2^2*loadedWord true b true y+bits z s%2^2) 20
    w.testBit 0=(s ^^ !(z ^^ ((!b) && y))) := by decide +kernel

variable {x : Row}

theorem Loaded.trigger {b : Bool} (h : Loaded x b true true.toNat) :
    frame x 20 16=(x 16 ^^ !(x 17 ^^ ((!b) && x 18))) := by
  have u := h.cover (h.pack.prepend (twoCells x)) 20
  exact (u 0 (by decide : 0<2+width 1)).trans (triggerTable b (x 18) (x 17) (x 16))

theorem Loaded.nand (h : Loaded x false true true.toNat) :
    frame x 21 16=(x 16 ^^ !(x 17 && x 18)) := by
  have u := h.cover (h.pack.prepend (twoCells x)) 21
  exact (u 0 (by decide : 0<2+width 1)).trans (nandTable (x 18) (x 17) (x 16))

theorem Loaded.nands (h : Loaded x false true true.toNat) (n : Nat) :
    let u := visit true n
    let v := frame x u
    marked true (frame x (u+20)) ∧
    frame x (u+21) 16=(v 16 ^^ !(v 17 && v 18)) ∧
    (frame x (u+21) 16=v 16 ↔ (count x+3*n)%4=3) := by
  have p := (h.visits n).1
  rw [show storeAt true false true n=false by unfold storeAt;split <;> rfl] at p
  have e : ∀y z s : Bool,(s ^^ !(z && y))=s ↔ 2*z.toNat+y.toNat=3 := by decide
  dsimp only
  rw [Ruler.add x _ 21,p.nand,←h.down n]
  exact ⟨(h.emits n).2 rfl,rfl,e _ _ _⟩

end Rule30.Period20.Memory
