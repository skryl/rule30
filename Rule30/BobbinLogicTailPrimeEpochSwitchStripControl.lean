import Rule30.BobbinLogicTailPrimeEpochSwitchStripWord

/-! A branch on newly written data. The head 00 reads c,d and
rewrites four cells. Two ticks later either the head has advanced
or 00 is back with an updated pair. Every statement allows an
arbitrary remaining suffix, including the empty one. -/
namespace Rule30.WriteChain.Strip

def Ready (w : Word) := atBit w 0=false ∧ atBit w 1=false

def Pair (w : Word) (c d : Bool) := Ready w ∧ atBit w 2=c ∧ atBit w 3=d

def Test (w : Word) := atBit w 2 || atBit w 3

def Next (w : Word) := atBit w 4 || atBit w 5

variable {w : Word} {c d : Bool}

theorem cutPositive (w : Word) :
    0<(cut w).1 ↔ atBit w 0=false ∧ atBit w 1=true := by
  cases w with
  | nil => simp [cut,atBit]
  | cons a w =>
    cases a with
    | true => simp [cut,atBit]
    | false =>
      cases w with
      | nil => simp [cut,atBit]
      | cons b w => cases b <;> simp [cut,atBit]

theorem chooses (w : Word) :
    0<skip w ↔ (atBit w 0=false ∧ atBit w 1=true) ∨
      (atBit w 0=true ∧ atBit w 1=false ∧ atBit w 2=false) := by
  rw [skip,cutPositive,atRaw,atRaw,atBit,atBit]
  cases atBit w 0 <;> cases atBit w 1 <;> cases atBit w 2 <;> decide

theorem normal.chooses (h : normal w) :
    0<skip w ↔ atBit w 0=true ∧ atBit w 1=false ∧ atBit w 2=false := by
  rw [Strip.chooses]
  exact or_iff_right (fun c => h.miss.elim (fun p => p c.1) (fun p => p c.2))

theorem holds (e : skip w=0) : tick w=raw true w := by
  have g : pad (skip w) (tick w)=raw true w := join _
  rw [e] at g
  exact g

theorem sign (w : Word) (a : atBit w 0=true) (b : atBit w 1=true) :
    skip w=0 := by
  apply Nat.eq_zero_of_not_pos
  simp [chooses,a,b]

theorem Ready.still (h : Ready w) : skip w=0 := by
  apply Nat.eq_zero_of_not_pos
  simp [chooses,h.1,h.2]

theorem Ready.read (h : Ready w) :
    atBit (tick w) 0=true ∧ atBit (tick w) 1=atBit w 2 ∧ atBit (tick w) 2=Test w := by
  rw [holds h.still,atRaw,atRaw,atRaw]
  simp [atBit,localRule,h.1,h.2,Test]

theorem Ready.decide (h : Ready w) : 0<skip (tick w) ↔ Test w=false := by
  rw [chooses,h.read.1,h.read.2.1,h.read.2.2]
  simp [Test]

theorem Ready.retry (h : Ready w) (p : Test w=true) : skip (tick w)=0 :=
  Nat.eq_zero_of_not_pos fun q => by rw [h.decide,p] at q;contradiction

theorem Ready.repeat (h : Ready w) (p : Test w=true) : Ready (tick (tick w)) := by
  rw [holds (h.retry p)]
  unfold Ready
  rw [atRaw,atRaw,atBit,atBit,h.read.1,h.read.2.1,h.read.2.2,p]
  simp [localRule]

theorem Pair.update (h : Pair w c d) (p : (c || d)=true) :
    Pair (tick (tick w)) (!c) (c && d && Next w) := by
  have e : Test w=true := by rw [Test,h.2.1,h.2.2,p]
  refine ⟨h.1.repeat e,?_⟩
  rw [holds (h.1.retry e),holds h.1.still]
  simp only [atRaw,atBit,h.1.1,h.1.2,h.2.1,h.2.2,Next]
  cases c <;> cases d <;> cases atBit w 4 <;> cases atBit w 5 <;> first | rfl | decide | contradiction

theorem Pair.xy (h : Pair w false true) : Pair (tick (tick w)) true false :=
  h.update rfl

theorem Pair.yx (h : Pair w true false) : Pair (tick (tick w)) false false :=
  h.update rfl

theorem Pair.yy (h : Pair w true true) : Pair (tick (tick w)) false (Next w) :=
  h.update rfl

theorem Pair.xx (h : Pair w false false) : 0<skip (tick w) :=
  h.1.decide.mpr (by rw [Test,h.2.1,h.2.2];rfl)

end Rule30.WriteChain.Strip
