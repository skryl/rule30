import Rule30.Period20MemoryDelay

/-! Four reply words at the same seven moving sites. The unchanged cycle never displays any of them. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def digit (f : Nat) : Fin 4 := ⟨f%20/5,by omega⟩

/-- Bit zero of the numeral is the westernmost observed cell. -/
def code (i : Fin 4) : Nat :=
  match i.val with
  | 0 => 102
  | 1 => 76
  | 2 => 103
  | _ => 77

def appears (x : Row) (i : Fin 4) := Block.atSite ⟨7,code i⟩ x 19

def sees (x : Row) : Prop := ∃i,appears x i

theorem different : ∀i j : Fin 4,code i=code j → i=j := by decide +kernel

theorem shortCode : ∀i : Fin 4,code i<2^7 := by decide +kernel

variable {x : Row} {p : Block} {f : Nat} {i j : Fin 4}

theorem matchCode (h : p.atSite x 19) (l : 7≤p.width) :
    appears x i ↔ p.bits%128=code i := by
  constructor
  · intro q
    apply Nat.eq_of_testBit_eq
    intro a
    rw [show 128=2^7 by rfl,Nat.testBit_mod_two_pow]
    by_cases b : a<7
    · rw [decide_eq_true b,Bool.true_and,←h a (by omega)]
      exact q a b
    rw [decide_eq_false b,Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (shortCode i)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  intro e a b
  change a<7 at b
  change x _=(code i).testBit a
  rw [h a (by omega),←e,show 128=2^7 by rfl,Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and]

theorem uniqueCode (a : appears x i) (b : appears x j) : i=j := by
  apply different
  have e := (matchCode (p:=⟨7,code i⟩) a (Nat.le_refl 7)).mp b
  rwa [Nat.mod_eq_of_lt (shortCode i)] at e

def lane (t : Nat) : Block := ⟨10,word t >>> 223⟩
def contact (t : Nat) : Block := ⟨12,(lane t).bits % 1024 + 2048⟩

theorem ordinary (t : Nat) : (lane t).atSite (row t) 19 := by
  intro k h
  change k<10 at h
  change row _ _=(word t >>> 223).testBit k
  rw [interval _ _ (by omega) (by omega),Nat.testBit_shiftRight,
    show (19+↑k+204 : Int).toNat=223+k by omega]

theorem Waiting.near (h : Waiting x f 0) : (contact f).atSite x 19 := by
  intro n l
  change n<12 at l
  by_cases a : n<10
  · rw [h.left _ (by unfold pos;omega)]
    have check : ∀r : Fin 40,∀j : Fin 10,
        (lane r.val).bits.testBit j.val=(contact r.val).bits.testBit j.val := by decide +kernel
    have g := check ⟨f%40,by omega⟩ ⟨n,a⟩
    simp only [lane,contact,word,Nat.mod_mod] at g
    exact (ordinary f n a).trans g
  have q : ∀s : Fin 40,(contact s.val).bits.testBit 10=false ∧
      (contact s.val).bits.testBit 11=true := by decide +kernel
  have u := q ⟨f%40,by omega⟩
  simp only [contact,lane,word,Nat.mod_mod] at u
  rcases (show n=10 ∨ n=11 by omega) with rfl|rfl
  · exact h.first.trans u.1.symm
  exact h.second.trans u.2.symm

set_option maxHeartbeats 48000000 in
theorem clearTable : ∀r : Fin 40,∀b : Fin 4,(lane r.val).bits%128≠code b := by decide +kernel

theorem clear (t : Nat) : ¬sees (row t) := by
  rintro ⟨b,h⟩
  have g := clearTable ⟨t%40,by omega⟩ b
  simp only [lane,word,Nat.mod_mod] at g
  exact g ((matchCode (ordinary t) (by decide : 7≤10)).mp h)

theorem firstTable : ∀r : Fin 8,
    (7≤((contact (5*r.val)).after 5).width ∧
      ((contact (5*r.val)).after 5).bits%128=code (digit (5*r.val))) ∧
    ∀t : Fin 5,7≤((contact (5*r.val)).after t.val).width ∧
      ∀b : Fin 4,((contact (5*r.val)).after t.val).bits%128≠code b := by decide +kernel

theorem Waiting.fires (h : Waiting x f 0) :
    appears (frame x 5) (digit f) ∧ ∀t<5,¬sees (frame x t) := by
  have p := h.aligned
  have g := firstTable ⟨f%40/5,by omega⟩
  rw [show (⟨f%40/5,by omega⟩ : Fin 8).val=f%40/5 by rfl,
    show 5*(f%40/5)=f%40 by omega] at g
  have d : digit (f%40)=digit f := Fin.ext (by dsimp [digit];omega)
  rw [d,show contact (f%40)=contact f by simp only [contact,lane,word,Nat.mod_mod]] at g
  refine ⟨(matchCode (Block.run h.near 5) g.1.1).mpr g.1.2,?_⟩
  rintro t lt ⟨b,q⟩
  obtain ⟨l,e⟩ := g.2 ⟨t,lt⟩
  exact e b ((matchCode (Block.run h.near t) l).mp q)

end Rule30.Period20.Memory
