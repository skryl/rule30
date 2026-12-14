import Rule30.Quad.WavePanel

/-! A conditional clock divider. The cell at j−5 is a carry
at period 2048 or 4096, according to the newly stored selector.
The updated operand is used on the way to the next call. -/
namespace Rule30.Quad.Wave.Panel
open Ruler Glider

variable {x y : Row} {j : Int} {a z : Bool} {r : Reg} {m : Nat}

theorem half (h : Armed x j a) :
    Armed (frame x 4096) j a ∧ regs (frame x 4096) j=(regs x j).next a := by
  have b := close (store h).1
  rw [←add,(store h).2] at b
  have e (v : Reg) : (v.store a).close a=v.next a := by
    obtain ⟨d,e,f⟩ := v
    cases a <;> cases d <;> cases e <;> cases f <;> rfl
  rw [e] at b
  exact b

theorem restore (h : Armed x j a) :
    Armed (frame x 8192) j a ∧ regs (frame x 8192) j=regs x j := by
  have b := half (half h).1
  rw [←add,(half h).2] at b
  have e (v : Reg) : (v.next a).next a=v := by
    obtain ⟨d,e,f⟩ := v
    cases a <;> cases d <;> cases e <;> cases f <;> rfl
  rw [e] at b
  exact b

theorem every (h : Armed x j a) (m : Nat) :
    Armed (frame x (8192*m)) j a ∧ regs (frame x (8192*m)) j=regs x j := by
  induction m with
  | zero => rw [Nat.mul_zero,origin];exact ⟨h,rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ,add]
    have b := restore ih.1
    rw [ih.2] at b
    exact b

/-- The second read returns both operands intact and delivers
their original selected value into unrestricted F by XOR. -/
theorem received (h : Armed x j a) :
    let v := regs x j
    cells (frame x 7940) j=cells x j ∧
    regs (frame x 7940) j=⟨v.d,v.e,v.f ^^ v.select a⟩ := by
  have g := half h
  have b := store g.1
  have c := read b.1
  rw [←add,←add,b.2,g.2] at c
  have e (v : Reg) : ((v.next a).store a).read a=⟨v.d,v.e,v.f ^^ v.select a⟩ := by
    obtain ⟨d,e,f⟩ := v
    cases a <;> cases d <;> cases e <;> cases f <;> rfl
  rw [e] at c
  rw [Top.bits h]
  exact c

def address (j : Int) (a : Bool) := if a then j-3 else j-5

theorem Top.upper (h : Top x j a z) {w : Bool} (g : Top y j a w) :
    ∀ k>j-3,y k=x k := by
  intro k hk
  let i := (k-(j-2)).toNat
  have eq : (code a z >>> 1)=(code a w >>> 1) := by
    cases a <;> cases z <;> cases w <;> decide
  rw [show k=j-3+↑(1+i:Nat) by unfold i;omega,←g (2+i) _ (by omega),
    ←h (2+i) _ (by omega),←Nat.testBit_shiftRight,←Nat.testBit_shiftRight,eq]

theorem first (h : Armed x j a) : Edge x (address j a) 2048 := by
  have g := store h
  have top := Top.upper h g.1
  have hz := congrArg Bits.z (Top.bits h)
  have yz := congrArg Bits.z (Top.bits g.1)
  have hd := congrArg Reg.d g.2
  have he := congrArg Reg.e g.2
  simp only [regs,Reg.store,cells] at hz yz hd he
  cases a
  · rw [address,if_neg (by decide)]
    refine ⟨by simp [he],?_⟩
    intro k hk
    by_cases i : k>j-3
    · exact top k i
    rcases (show k=j-3 ∨ k=j-4 by omega) with eq|eq
    · simp [eq,hz,yz]
    simp [eq,hd]
  rw [address,if_pos rfl]
  exact ⟨by simp [hz,yz],top⟩

theorem second (h : Armed x j true) : Edge x (j-5) 4096 := by
  have g := half h
  have top := Top.upper h g.1
  have hz := congrArg Bits.z (Top.bits h)
  have yz := congrArg Bits.z (Top.bits g.1)
  have hd := congrArg Reg.d g.2
  have he := congrArg Reg.e g.2
  simp only [regs,Reg.next,cells] at hz yz hd he
  refine ⟨by simp [he],?_⟩
  intro k hk
  by_cases i : k>j-3
  · exact top k i
  rcases (show k=j-3 ∨ k=j-4 by omega) with eq|eq
  · simp [eq,hz,yz]
  simp [eq,hd]

def pace (a : Bool) := if a then 4096 else 2048

theorem divider (h : Armed x j a) : Edge x (j-5) (pace a) := by
  cases a
  · simpa [address,pace] using first h
  simpa [pace] using second h

theorem oscillator (h : Armed x j a) (t m : Nat) :
    let y := frame x t
    frame y (pace a*m) (j-5)=(y (j-5) ^^ decide (m%2=1)) ∧
    Fixed y (j-5) (pace a*m) :=
  ⟨((divider h).shift t).parity m,((divider h).shift t).fixed.repeat m⟩

structure Reaction (x : Row) (j : Int) (a : Bool) : Prop where
  armed : Armed x j a
  choose : delta x 2048 (j-4)=a ∧ delta x 2048 (j-5)=(!a)
  query : let y := frame x 2048
          delta y 22 (j-6)=(regs y j).select a ∧
          delta y 236 (j-6)=(!y (j-4)) ∧ delta y 236 (j-5)=y (j-4)
  next : regs (frame x 4096) j=(regs x j).next a
  carry : Edge x (address j a) 2048
  rate : Edge x (j-5) (pace a)

theorem reaction (h : Armed x j a) : Reaction x j a := by
  have g := store h
  have d := congrArg Reg.d g.2
  have e := congrArg Reg.e g.2
  simp only [regs,Reg.store] at d e
  exact ⟨h,by simp [delta,d,e],reply g.1,(half h).2,first h,divider h⟩

theorem cycle (h : Armed x j a) (n : Nat) :
    let y := frame x (8192*n)
    let v := regs x j
    regs y j=v ∧ Reaction y j a ∧ Reaction (frame y 4096) j a ∧
      cells (frame y 7940) j=cells x j ∧
      regs (frame y 7940) j=⟨v.d,v.e,v.f ^^ v.select a⟩ ∧
      regs (frame y 8192) j=v := by
  have g := every h n
  have r := received g.1
  rw [Top.bits g.1,g.2] at r
  rw [Top.bits h]
  exact ⟨g.2,reaction g.1,reaction (half g.1).1,r.1,r.2,(restore g.1).2.trans g.2⟩

end Rule30.Quad.Wave.Panel
