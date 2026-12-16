import Rule30.HiddenTileHollyFourRingTurn

/-! No decoding of phase numbers is needed to read the queue.
All four entries occur at fixed offsets from the block origin. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Ring
open Recurrent (frame)
open Rule30.Packet (evolve Has)
open Plan.Packed (join)
open Routing.Op (readied)

def atHead (x : Row) := run x 31 10
def atB (x : Row) := !run x 37 (-3)
def atC (x : Row) := run x 11 6
def atD (x : Row) := !x 16
def packet (j : Nibble) := join 1 19 431285 (shell j)

theorem positions (i : Nibble) :
    (evolve (packet (shiftBy (code i) 2)) 5).testBit 36=a i ∧
    (!(evolve (packet (shiftBy (code i) 2)) 11).testBit 17)=b i ∧
    (evolve (packet (code i)) 11).testBit 14=c i ∧
    (!(shell (code i)).testBit 16)=d i := by decide +revert +kernel

variable {x y : Row} {i : Nibble} {op : Bool}

theorem commandWord {i : Nibble} (g : Store x (batch advance y) i) :
    Has x (-19) (19+span i) (packet i) := by
  have p : guard 431285=true := by have h:=advanceSafe;simpa [advance] using h
  have a : Has x (-19) 19 431285 := (readied (shielded p) (y:=y) g.base).1
  exact a.append g.word

theorem youngest (g : Stored x y i) : atD x=d i := by
  have h := (visible (code i)).1
  exact (congrArg Bool.not (g.word 16 (by omega)).symm).trans (positions i).2.2.2

theorem before {k : Nat} (g : Store x (carry (k+1) y) i) :
    Has x (-19) (19+span i) (packet i) := by
  rw [carry,List.replicate_succ] at g
  exact commandWord (y:=carry k y) g

theorem shown (g : Stored x (carry 16 y) i) :
    atHead x=a i ∧ atB x=b i ∧ atC x=c i ∧ atD x=d i := by
  have u := before (i:=code i) (k:=15) g
  have s : Store x (carry 2 (carry 14 y)) (code i) := by
    rw [←carry_add];exact g
  have m := loop (k:=2) (y:=carry 14 y) s
  have v := before (k:=13) m
  have w := (visible (code i)).1
  have z := (visible (shiftBy (code i) 2)).1
  have h := v.after (m:=37) 5 (by omega)
  have j := v.after (m:=18) 11 (by omega)
  have k := u.after (m:=15) 11 (by omega)
  have a0 : run (frame x 2) 5 22=atHead x := by
    unfold frame atHead
    rw [Recurrent.translate,←run_add];rfl
  have b0 : (!run (frame x 2) 11 9)=atB x := by
    unfold frame atB
    rw [Recurrent.translate,←run_add];rfl
  obtain ⟨r,t,f,_⟩ := positions i
  exact ⟨a0.symm.trans ((h 36 (by decide)).symm.trans r),
    b0.symm.trans ((congrArg Bool.not (j 17 (by decide)).symm).trans t),
    (k 14 (by decide)).symm.trans f,youngest g⟩

theorem exposed (g : Stored x (setup op y) i) :
    atHead x=a i ∧ atB x=b i ∧ atC x=c i ∧ atD x=d i :=
  shown (y:=finish op y) g

theorem emitted (g : Stored x (setup op y) i) :
    atD (frame x (cost op))=write op i :=
  (youngest (transfer g)).trans (slots op i).2.2.2

theorem departed (g : Stored x (setup op y) i) (l : i=4 ∨ i=12) :
    atD (frame x (cost op))=if op then atHead x else !atHead x := by
  rw [emitted g,(exposed g).1]
  rcases l with rfl|rfl <;> cases op <;> decide

theorem causal (g : Stored x (setup op y) i) :
    atD (frame (switch x) (cost op))≠atD (frame x (cost op)) ↔ i=4 := by
  rw [youngest (switched g),youngest (transfer g)]
  exact (effect op i).2.2.2

end Rule30.HiddenTile.Holly.Home.Four.Ring
