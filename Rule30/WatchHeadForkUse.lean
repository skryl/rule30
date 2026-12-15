import Rule30.WatchHeadForkStage

/-! The next instruction sees the physical zero result. Higher rays
continue to drain the original count and issue later writes while
this instruction is already in flight below them. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

variable {x y : Row} {j : Int} {q : Bool} {a : Stage} {s : Tape}

theorem setup (h : Entry x j q (a.place j y)) (g : a.valid q) :
    Below (frame x a.time) (gate (a.start j) y) (a.start j) := by
  have e := a.proper j
  apply prepared (p:=a.phase) _ (boundary h g).1
  intro k l
  rw [h.2 _ (by omega),Stage.place,paste,if_pos l]

theorem step (h : Entry x j q (a.place j y)) (g : a.valid q) :
    Entry (frame x (a.time+1)) (a.exit j) (a.result q) y := by
  rw [add]
  have e := setup h g
  have f := (gateBits e).switch (boundary h g).2
  rw [(a.arithmetic g).2] at f
  exact ⟨f,gateLow e⟩

theorem Entry.raw (h : Entry x j q y) : x (j+3)=q := h.1.raw

theorem Entry.replace (h : Entry x j q y) (v : Bool) :
    Entry (alter x j v) j v y := by
  have m : ∀ a u : Bool,∀ i : Fin 5,
      (marker u).testBit i.val=if i.val=3 then u else (marker a).testBit i.val := by
    decide +kernel
  constructor
  · intro i l
    rw [alter,m q v ⟨i,l⟩,h.1 _ l]
    simp [show (↑i:Int)=3 ↔ i=3 by omega]
  intro i l
  rw [alter,if_neg (by omega),h.2 _ l]

theorem Entry.launch (h : Entry x j q y) (d : Deck y j 8 s) : Live x j q s :=
  ⟨h.1,d.other h.2⟩

theorem firstWrite (h : Entry x j q (a.place j y)) (g : a.valid q) :
    frame x (a.time+1) (a.start j-1)=a.result q := by
  rw [show a.start j-1=a.exit j+3 by unfold Stage.exit;omega]
  exact (step h g).raw

theorem continued (h : Entry x j q (a.place j y)) (g : a.valid q)
    (p : Socket y (a.exit j)) (r : Nat) (l : r≤a.due q) :
    let k := a.start j
    let t := a.time+15*r
    let parity := decide (r%2=1)
    let final := decide (r=a.due q)
    frame x t (k-6)=parity ∧
    unit final (frame x (t+1)) (a.exit j) ∧
    frame x (t+5) (k-9)=parity ∧
    frame x (t+5) (k-7)=(parity || !final) ∧
    frame x (t+6) (k-9)=(!parity && !final) := by
  have e := series (saved (setup h g) p) (boundary h g).2 r l
  dsimp only
  rw [add, Nat.add_assoc a.time (15*r) 1,Nat.add_assoc a.time (15*r) 5,
    Nat.add_assoc a.time (15*r) 6,add x a.time,add x a.time,add x a.time]
  exact e

theorem nextInstruction (u : Job) (h : Entry x j q (a.place j y)) (g : a.valid q)
    (d : Deck y (a.exit j) 8 (u.build s)) :
    let z := a.result q
    let v := u.act z
    let t := a.time+1
    frame x t (a.start j-1)=z ∧
    frame x (t+510) (a.exit j-726)=v ∧
    Live (frame x (t+cost v)) (a.exit j-962) v s := by
  have e := (step h g).launch d
  dsimp only
  rw [add x (a.time+1),add x (a.time+1),show a.exit j-726=a.exit j-729+3 by omega]
  exact ⟨firstWrite h g,(execute u e).raw,timed u e⟩

theorem redirect (u : Job) (h : Entry x j q (a.place j y)) (g : a.valid q)
    (d : Deck y (a.exit j) 8 (u.build s)) (v : Bool) :
    let z := alter (frame x (a.time+1)) (a.exit j) v
    Live (frame z (cost (u.act v))) (a.exit j-962) (u.act v) s :=
  timed u (((step h g).replace v).launch d)

end Rule30.HeadFork
