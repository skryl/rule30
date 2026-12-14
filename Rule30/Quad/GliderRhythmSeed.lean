import Rule30.Quad.GliderRhythmChain

/-! The first command bit and the first remote datum can each be
changed at a single site. No initial bit below the first datum
depends on either. -/
namespace Rule30.Quad.Glider.Rhythm
open Packet Plan.Packed Ruler
open Courier (Below)

def start (j : Int) (gs : Program) (q : Bool) (y : Row) : Row := fun i =>
  if i<j then compile j gs y i
  else if i=j then q
  else if i<j+20 then (0x7d56:Nat).testBit (i-j).toNat else false

private theorem cap (q : Bool) (i : Fin 20) :
    (0x7d56 ||| q.toNat).testBit i.val=
      if i.val=0 then q else (0x7d56:Nat).testBit i.val := by
  decide +revert +kernel

theorem initial (j : Int) (gs : Program) (q : Bool) (y : Row) :
    Machine (start j gs q y) j q gs y := by
  have h : Has (start j gs q y) j 20 (0x7d56 ||| q.toNat) := by
    intro i hi
    rw [start,if_neg (by omega)]
    by_cases z : i=0
    · rw [if_pos (by omega),z]
      cases q <;> decide
    rw [if_neg (by omega),if_pos (by omega),show (j+↑i-j).toNat=i by omega]
    exact (cap q ⟨i,hi⟩).trans (if_neg z)
  constructor
  · cases q with
    | true => exact h
    | false =>
      intro s hs
      apply (after h s (m:=2) (by omega)).replace (Nat.le_refl _)
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> decide +kernel
  intro i hi
  rw [start,if_pos hi]

theorem single (j : Int) (gs : Program) (q : Bool) (y : Row) (i : Int) (ne : i≠j) :
    start j gs q y i=start j gs false y i := by
  simp only [start,if_neg ne]

theorem independent (j : Int) (n : Nat) (gs : Program) (q b : Bool) (y : Row) :
    let x := start j (.read n b::gs) q y
    x j=q ∧ x (index j n)=b ∧
      ∀ i,i≠j → i≠index j n → x i=start j (.read n false::gs) false y i := by
  let ops := Op.read n b::gs
  have h := initial j ops q y
  have a := h.read.1 0 (by unfold wait;omega)
  rw [origin] at a
  refine ⟨h.port.bit,a,?_⟩
  intro i hi ne
  rw [single _ _ q _ _ hi,start,start]
  split
  · rw [compile,compile,Op.load,Op.load,readAt,readAt,memory,memory,Courier.set,Courier.set,
      if_neg ne,if_neg ne]
  rfl

variable {x y : Row} {j : Int} {q b : Bool} {w : List Bool} {n : Nat} {gs : Program}

/-- On one unedited orbit the stored output controls the next
word test, with the full remaining program still usable. -/
theorem Machine.readTest (h : Machine x j q (.read n b::.test w::gs) y) :
    let k := index j n
    let written := frame x (wait n) k
    let z := frame x (wait n+744)
    written=(b ^^ q) ∧ z (k-999)=written ∧ frame z 1 (k-999-2)=(!written) ∧
      Machine (frame z (duration w)) (next (k-999) w) (result written w) gs y := by
  have a := h.step
  rw [readAt,Op.time,Op.eval] at a
  obtain ⟨_,r,u⟩ := h.read
  refine ⟨r,u,?_,?_⟩
  · rw [r]
    exact a.write.2.2
  rw [r]
  exact a.step

/-- The zero test selects whether the next memory bit is
complemented or left as it was at the scheduled contact. -/
theorem Machine.testRead (h : Machine x j q (.test w::.read n b::gs) y) :
    let k := next j w
    let z := frame x (duration w)
    let d := index k n
    z k=result q w ∧ z d=b ∧ frame z (wait n) d=(b ^^ z k) ∧
      Machine (frame z (wait n+744)) (d-999) (frame z (wait n) d) gs y := by
  have a : Machine (frame x (duration w)) (next j w) (result q w) (.read n b::gs) y := h.step
  have e := a.read.1 0 (by unfold wait;omega)
  rw [origin] at e
  have r := a.read.2.1
  have u := a.step
  rw [readAt] at u
  exact ⟨a.port.bit,e,r.trans (by rw [a.port.bit]),by rw [r];exact u⟩

end Rule30.Quad.Glider.Rhythm
