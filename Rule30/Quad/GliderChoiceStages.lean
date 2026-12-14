import Rule30.Quad.GliderChoiceTape

/-! A selected operand supplies the timing of the next launch.
The same statement holds with arbitrary two-cell replacements
at a lookup or a one-cell replacement at the subsequent write. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet
open Table (Stable Port)

structure Machine (x : Row) (j : Int) (q : Bool) (s : Stream) : Prop where
  port : Port x j q
  tape : Tape x j 0 s

structure Read (x : Row) (j : Int) (q a b : Bool) (s : Stream) : Prop where
  port : Port x j q
  bits : Table.Stored x (j-2753) a b
  unit : Block x (j-6513) .send 2
  tape : Tape x (j-6513) 40 s

structure Send (x : Row) (j : Int) (q : Bool) (s : Stream) : Prop where
  port : Port x j q
  unit : Block x (j-3760) .send 0
  tape : Tape x (j-3760) 38 s

variable {x : Row} {j : Int} {s : Stream} {q v a b : Bool}

theorem Send.use (h : Block x (j-3760) .send 0) (g : Tape x (j-3760) 38 s)
    (p : Table.Signal x j q v) :
    Stable x (j-3760) 36 (time v) ∧ Machine (frame x (time v)) (j-3760) (!v) s := by
  have w : Table.Signal x (j-3760+3760) q v := by rw [Int.sub_add_cancel];exact p
  obtain ⟨z,e⟩ := transmit h.read w
  exact ⟨z,e,(g.wait z (by decide)).align (by cases v <;> decide)⟩

theorem Send.step (h : Send x j q s) :
    Stable x (j-3760) 36 (time q) ∧ Machine (frame x (time q)) (j-3760) (!q) s :=
  use h.unit h.tape h.port.signal

theorem Send.change (h : Send x j q s) (v : Bool) :
    Machine (frame (Courier.set x (j+5) v) (time v)) (j-3760) (!v) s := by
  have g : Courier.Below (Courier.set x (j+5) v) x j := by
    intro i hi
    rw [Courier.set,if_neg (by omega)]
  exact (use (h.unit.keep (g.mono (by simp [Kind.width])))
    (h.tape.keep (g.mono (by omega))) (h.port.replace v)).2

theorem Read.load (h : Read x j q a b s) (u v : Bool) :
    Read (Table.put x (j-2753) u v) j q u v s := by
  have g : Courier.Below (Table.put x (j-2753) u v) x (j-2753) := by
    intro i hi
    exact (Table.putBits ..).2.2 _ (by omega) (by omega)
  refine ⟨?_,h.bits.load u v,h.unit.keep (g.mono (by rw [Kind.width];omega)),
    h.tape.keep (g.mono (by omega))⟩
  intro i hi
  rw [(Table.putBits ..).2.2 _ (by omega) (by omega)]
  exact h.port i hi

theorem Read.stage (h : Read x j q a b s) :
    Stable x (j-6513) 38 2114 ∧ Send (frame x 2114) (j-2753) (Table.pick a b q) s := by
  have p : Port x (j-2753+2753) q := by rw [Int.sub_add_cancel];exact h.port
  obtain ⟨z,g⟩ := Table.cross h.bits p
  rw [show j-2753=j-6513+↑Kind.send.width by rw [Kind.width];omega] at z
  have f := h.unit.stable z (by decide)
  have u := h.unit.wait z (by decide)
  have d := h.tape.wait f (by decide)
  refine ⟨f,g,?_,?_⟩
  · rw [show j-2753-3760=j-6513 by omega]
    exact u.align (by decide)
  rw [show j-2753-3760=j-6513 by omega]
  exact d.align (by decide)

theorem Read.write (h : Read x j q a b s) :
    x (j+5)=q ∧ x (j-65)=a ∧ x (j-18)=b ∧ x (j-2748)=true ∧
    frame x 2114 (j-2748)=Table.pick a b q := by
  obtain ⟨l,r,c⟩ := h.bits.bits
  have w := h.stage.2.port.bit
  rw [show j-2753+2688=j-65 by omega] at l
  rw [show j-2753+2735=j-18 by omega] at r
  rw [show j-2753+5=j-2748 by omega] at c w
  exact ⟨h.port.bit,l,r,c,w⟩

theorem Read.advance (h : Read x j q a b s) :
    let v := Table.pick a b q
    Stable x (j-6513) 38 (4974+46*v.toNat) ∧
    Machine (frame x (4974+46*v.toNat)) (j-6513) (!v) s := by
  obtain ⟨g,u⟩ := h.stage
  obtain ⟨d,f⟩ := u.step
  rw [show j-2753-3760=j-6513 by omega] at d f
  rw [←add] at f
  dsimp only
  rw [show 4974+46*(Table.pick a b q).toNat=2114+time (Table.pick a b q) by unfold time;omega]
  exact ⟨chain g d (by decide),f⟩

theorem Read.replace (h : Read x j q a b s) (v : Bool) :
    Machine (frame (Courier.set (frame x 2114) (j-2748) v) (time v)) (j-6513) (!v) s := by
  have f := h.stage.2.change v
  rwa [show j-2753+5=j-2748 by omega,show j-2753-3760=j-6513 by omega] at f

theorem Machine.stage (h : Machine x j q s) :
    Stable x (j-9266) 40 2114 ∧
    Read (frame x 2114) (j-2753) (choose (s 0) q) true false (drop s 1) := by
  have d := h.tape.head
  have p : Port x (j-2753+2753) q := by rw [Int.sub_add_cancel];exact h.port
  obtain ⟨g,u⟩ := instruction (d:=s 0) d.front.read p
  rw [show j-2753=j-5506+↑data.width by rw [data,Kind.width];omega] at g
  have b := (d.memory.wait g (by decide)).align (u:=0) (by decide)
  have z := d.memory.stable g (by decide)
  rw [show j-5506=j-9266+↑Kind.send.width by rw [Kind.width];omega] at z
  have r := d.send.stable z (by decide)
  refine ⟨r,u,?_,?_,?_⟩
  · rw [show j-2753-2753=j-5506 by omega]
    exact b.read.replace (Nat.le_refl _) (by decide +kernel)
  · rw [show j-2753-6513=j-9266 by omega]
    exact (d.send.wait z (by decide)).align (by decide)
  rw [show j-2753-6513=j-9266 by omega]
  exact (h.tape.tail.wait r (by decide)).align (by decide)

def cost (q : Bool) := 7088+46*(!q).toNat

theorem Machine.step (h : Machine x j q s) :
    let v := choose (s 0) q
    Stable x (j-9266) 40 (cost v) ∧
    Machine (frame x (cost v)) (j-9266) v (drop s 1) := by
  obtain ⟨g,u⟩ := h.stage
  have a := u.advance
  dsimp only at a ⊢
  rw [show j-2753-6513=j-9266 by omega,show Table.pick true false (choose (s 0) q)=
    (!(choose (s 0) q)) by cases choose (s 0) q <;> decide,Bool.not_not] at a
  rw [show cost (choose (s 0) q)=2114+(4974+46*(!(choose (s 0) q)).toNat) by unfold cost;omega,add]
  exact ⟨chain g a.1 (by decide),a.2⟩

end Rule30.Quad.Glider.Choice
