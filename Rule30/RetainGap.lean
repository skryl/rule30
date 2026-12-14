import Rule30.RetainMatch

/-!
The long gap is the identity on all three wires. This holds with any
of the three cells changed at the write, and all cells farther left
unrestricted. An address change at the input of the selective gate
changes both data outputs. The new address and all new data survive.
-/
namespace Rule30.Rotor.Retain
open Ruler

structure Station (x : Row) (j : Int) (p : Nat) (s : Slot) : Prop where
  power : Power x j
  edge : Rightmost (frame x p) x j
  clock : Fits (action x j p) s
  enough : 18525≤p

def Slot.gap (s : Slot) (p : Nat) := p+s.get-s.endTime

variable {x y z : Row} {j : Int} {p t : Nat} {s : Slot}

/-- An arbitrary replacement at tick t can be realized by changing
only the corresponding three cells on the initial row. -/
theorem realize (x y : Row) (j : Int) (t : Nat) :
    ∃ z, Above z x j ∧ reg (frame z t) j=reg y j := by
  obtain ⟨z,save,v⟩ := load x (j+1) t 3 y
  refine ⟨z,fun k hk => save k (.inr (by omega)),?_⟩
  rw [reg,reg,v _ (by omega) (by omega),v _ (by omega) (by omega),v _ (by omega) (by omega)]

theorem Station.budget (h : Station x j p s) : s.endTime+s.gap p=p+s.get := by
  have := h.clock.bound
  have := h.enough
  unfold Slot.gap;omega

theorem Station.put (h : Station x j p s) (e : Above y (frame x s.put) j) :
    reg (frame y s.duration) j = (reg y j).write := by
  obtain ⟨z,same,pre⟩ := realize x y j s.put
  have a := (same.after s.put).thenEq e.symm
  have b := a.simple pre s.duration
  rw [← add] at b
  rw [← b,← pre]
  exact h.clock.write h.power h.edge same

/-- No assumptions on the new address or either new data cell. Every
possible replacement survives in place all the way to the next read. -/
theorem Station.keep (h : Station x j p s) (e : Above y (frame x s.endTime) j) :
    reg (frame y (s.gap p)) j=reg y j ∧
    Above (frame y (s.gap p)) (frame x s.get) j := by
  obtain ⟨z,same,pre⟩ := realize x y j s.endTime
  have a := (same.after s.endTime).thenEq e.symm
  have b := a.simple pre (s.gap p)
  have right := e.after (s.gap p)
  rw [← add,h.budget,add] at b right
  have c := (h.clock.matching h.power h.edge same).2
  exact ⟨b.symm.trans (c.symm.trans pre),right.thenEq ((show Above (frame x p) x j from
    h.edge.2).after _)⟩

/-- The read gate is independent of all register bits, including the
old target, which need not be preserved through the gap. -/
theorem Station.take (h : Station x j p s) (e : Above y (frame x s.get) j) :
    Intake y j ∧ signal y (j+1) := by
  obtain ⟨z,save,v⟩ := load x (j+1) s.get 4 y
  have a : Above z x j := fun k hk => save k (.inr (by omega))
  have b : Above (frame z s.get) y j := (a.after _).thenEq e.symm
  have eq : reg (frame z s.get) j=reg y j := by
    rw [reg,reg,v _ (by omega) (by omega),v _ (by omega) (by omega),v _ (by omega) (by omega)]
  have outer : Above (frame z s.get) y (j-4) := by
    intro k hk
    by_cases far : j<k
    · exact b _ far
    exact v _ (by omega) (by omega)
  have r := (h.power.copy a).intake s.begin
  change Intake (frame z s.get) j at r
  rw [Intake,b.simple eq 80,eq,(outer.after 80) _ (by omega),outer _ (by omega)] at r
  exact ⟨r,fun k hk => (e _ (by omega)).trans (h.power.arrive s.begin k hk)⟩

/-- If all three outputs of the selective write are replaced, the next
eighty ticks consume exactly the replacement. The readout is the actual
change in the target, so it makes no assumption about the old target. -/
theorem Station.consume (h : Station x j p s) (e : Above y (frame x s.endTime) j) :
    let q := frame y (s.gap p)
    reg q j=reg y j ∧ signal q (j+1) ∧
    reg (frame q 80) j=(reg y j).read ∧
    (q (j-3) ^^ frame q 80 (j-3))=(reg y j).selected := by
  obtain ⟨eq,b⟩ := h.keep e
  obtain ⟨⟨u,v⟩,a⟩ := h.take b
  rw [eq] at u v
  exact ⟨eq,a,u,by rw [v];simp⟩

/-- The write, gap and read as one map. The written bit is read and
complemented a second time. The untouched bit passes through both
operations unchanged. This holds for all eight input triples. -/
theorem Station.path (h : Station x j p s) (e : Above y (frame x s.put) j) :
    let a := reg y j
    let w := frame y s.duration
    let q := frame w (s.gap p)
    reg w j=a.write ∧ reg q j=a.write ∧
    reg (frame q 80) j=⟨!a.addr,a.low,a.high⟩ ∧
    (q (j-3) ^^ frame q 80 (j-3))=(!a.selected) := by
  have w := h.put e
  have right : Above (frame y s.duration) (frame x s.endTime) j := by
    rw [Slot.endTime,add];exact e.after _
  obtain ⟨v,_,r,b⟩ := h.consume right
  rw [w] at v r b
  have k (a : Triple) : a.write.selected=(!a.selected) := by
    rcases a with ⟨a,c,d⟩;decide +revert +kernel
  rw [(twice _).2] at r
  rw [k] at b
  exact ⟨w,v,r,b⟩

end Rule30.Rotor.Retain
