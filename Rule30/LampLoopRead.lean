import Rule30.LampLoopWrite

/-!
On the long branch the newly written fourth cell returns to site
one twice. Even after the intervening pass, it matters to the first
four cells of the next instruction. Three cells do not suffice.
-/
namespace Rule30.Quick.LampLoop

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 50000000

/-- The two NAND operands and the two adjacent cells. -/
def field (u : Row) : List Bool := [u 3,u 4,u 5,u 6]

/-- Data at a genuine instruction, as tested by a fixed detector. -/
theorem marked {u : Row} (h : Pace.Computes u) (v : Row) :
    (Pace.marker (field v)).fires u ↔ field u=field v := by
  rw [Pace.prior,and_iff_right h.1,and_iff_right h.2.1]
  constructor
  · intro p
    have a : u 3=v 3 := p ⟨0,by simp [field]⟩
    have b : u 4=v 4 := p ⟨1,by simp [field]⟩
    have c : u 5=v 5 := p ⟨2,by simp [field]⟩
    have d : u 6=v 6 := p ⟨3,by simp [field]⟩
    exact by simp only [field,a,b,c,d]
  intro p
  rw [←p]
  rintro ⟨i,l⟩
  change i<4 at l
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _+4 => omega

private def recovered (x : Nat) : List Bool :=
  let y := sweep (Quick.next x) 1
  [y.testBit 2,y.testBit 3,y.testBit 4,y.testBit 5]

private theorem table : ∀ i : Fin 8, ∀ j : Fin 512,
    let y := 8*(i.val+8*j.val)
    recovered y ≠ recovered (y ^^^ 8) := by
  decide +kernel

variable {x y : Nat}

private theorem retained (h : Agree x y 15) : recovered x=recovered y := by
  have a : Agree (Quick.next x) (Quick.next y) 7 := h.sweep
  have b : Agree (sweep (Quick.next x) 1) (sweep (Quick.next y) 1) 6 := a.sweep
  unfold recovered
  dsimp only
  rw [b 2 (by decide),b 3 (by decide),b 4 (by decide),b 5 (by decide)]

private theorem zero (h : Ready x) (e : enable x=false) : x%8=0 := by
  change x.testBit 0 = false at e
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 8=2^3 by decide,Nat.testBit_mod_two_pow]
  match i with
  | 0 => exact e
  | 1 => exact h.1.trans e
  | 2 => exact h.2 e
  | j+3 => rw [decide_eq_false (by omega),Bool.false_and,Nat.zero_testBit]

private theorem unequal (h : Ready x) (e : enable x=false) :
    recovered x ≠ recovered (x ^^^ 8) := by
  let y := x%2^15
  have a : Agree x y 15 := Agree.truncate x 15
  have b : Agree (x ^^^ 8) (y ^^^ 8) 15 := by
    intro i l
    rw [Nat.testBit_xor,Nat.testBit_xor,a i l]
  have l : y < 32768 := Nat.mod_lt _ (by decide)
  have g : y%8=0 := by
    have := zero h e
    unfold y
    omega
  rw [retained a,retained b]
  have v := table ⟨(y/8)%8,by omega⟩ ⟨y/64,by omega⟩
  dsimp only at v
  rw [show 8*((y/8)%8+8*(y/64))=y by omega] at v
  exact v

theorem flipped (h : Ready x) : Ready (x ^^^ 8) := by
  unfold Ready
  simp only [Nat.testBit_xor, show (8:Nat).testBit 1 = false by decide,
    show (8:Nat).testBit 0 = false by decide, show (8:Nat).testBit 2 = false by decide,
    Bool.xor_false]
  exact h

theorem same (x : Nat) : enable (x ^^^ 8)=enable x := by
  rw [enable,enable,Nat.testBit_xor,show (8:Nat).testBit 0=false by decide,Bool.xor_false]

theorem long (h : Ready x) (e : enable x=false) :
    field (run (row x) 9) ≠ field (run (LampNand.flip (row x)) 9) := by
  rw [LampNand.flip_row,show 9=8*1+1 by decide,h.phase 1 1 (by decide),
    (flipped h).phase 1 1 (by decide)]
  exact unequal h e

/-- Before the long branch rejoins the instruction sequence the
written bit reaches the first register site at two separate ticks. -/
theorem echo (h : Ready x) (e : enable x=false) :
    run (row x) 3 1=row x 4 ∧ run (row x) 5 1=row x 4 := by
  rw [h.partial 3 (by decide),h.partial 5 (by decide),edge,edge,h.logic.1,h.logic.2.2.1]
  change x.testBit 0=false at e
  rw [mux,e]
  exact ⟨rfl,rfl⟩

/-- A real low transfer for which the two operands and command
flag agree in both versions. The fourth field cell separates them. -/
theorem sharp :
    Ready 115 ∧ LampNand.transferOf false 115=true ∧
    let u := run (row 115) 8
    let a := run u 9
    let b := run (LampNand.flip u) 9
    a 3=b 3 ∧ a 4=b 4 ∧ a 5=b 5 ∧ a 6≠b 6 := by
  have h : Ready 115 := by decide
  refine ⟨h,by decide,?_⟩
  dsimp only
  rw [h.pass,LampNand.flip_row,show 9=8*1+1 by decide,h.next.phase 1 1 (by decide),
    (flipped h.next).phase 1 1 (by decide)]
  decide +kernel

end Rule30.Quick.LampLoop
