import Rule30.CouplerFluteReturn

/-! Read eleven zeros followed by one at a single fixed site.
The detector runs at every tick, including across all round boundaries. -/
namespace Rule30.Coupler.Flute
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v : Nat}

def Report (x : Row) (a : Int) (t : Nat) :=
  11≤t ∧ run x t a=true ∧ ∀s<t,t≤s+11 → run x s a=false

def FirstCall (x : Row) (a : Int) (k : Nat) :=
  Call x a k ∧ ∀j<k,¬Call x a j

def FirstReport (x : Row) (a : Int) (t : Nat) :=
  Report x a t ∧ ∀s<t,¬Report x a s

theorem fixed (h : Ready x a) (l : 12≤t%16) (e : t%16≤14) : run x t a=true := by
  have q : ∀p : Fin 5,∀r : Fin 16,12≤r.val → r.val≤14 →
      (note p.val).testBit r.val=true := by decide +kernel
  rw [line h]
  exact q ⟨_,range ..⟩ ⟨_,by omega⟩ l e

theorem phase (h : Ready x a) (e : Report x a t) : t%16=12 := by
  obtain ⟨w,q,z⟩ := e
  have p : ∀k : Fin 5,∀r : Fin 16,(note k.val).testBit r.val=true →
      r.val≤7 ∨ (12≤r.val ∧ r.val≤14) := by decide +kernel
  rw [line h] at q
  have y : t%16≤7 ∨ (12≤t%16 ∧ t%16≤14) :=
    p ⟨_,range ..⟩ ⟨_,by omega⟩ q
  by_cases b : t%16=12
  · exact b
  have f : ∃s,s<t ∧ t≤s+11 ∧ 12≤s%16 ∧ s%16≤14 := by
    rcases y with l|l
    · exact ⟨t-t%16-2,by omega,by omega,by omega,by omega⟩
    exact ⟨t-1,by omega,by omega,by omega,by omega⟩
  obtain ⟨s,d,l,r,g⟩ := f
  exact False.elim (Bool.false_ne_true ((z s d l).symm.trans (fixed h r g)))

theorem sampled (h : Ready x a) (k : Nat) : Report x a (16*k+12) ↔ Call x a k := by
  rw [←select]
  constructor
  · intro e
    have v := e.2.2 (16*k+1) (by omega) (by omega)
    rw [port h k (by decide)] at v
    have q : ∀p : Fin 5,(note p.val).testBit 1=false → p.val=0 := by decide +kernel
    exact q ⟨_,range ..⟩ v
  intro q
  refine ⟨by omega,fixed h (by omega) (by omega),?_⟩
  intro s d l
  have p := port h k (by omega : s-16*k<16)
  rw [Nat.add_sub_of_le (by omega),q] at p
  have v : ∀j : Fin 12,(note 0).testBit j.val=false := by decide +kernel
  rw [p]
  exact v ⟨_,by omega⟩

theorem exactTime (h : Ready x a) :
    Report x a t ↔ ∃k,Call x a k ∧ t=16*k+12 := by
  constructor
  · intro e
    have q : t=16*(t/16)+12 := by have := phase h e;omega
    exact ⟨_,(sampled h _).mp (q ▸ e),q⟩
  rintro ⟨k,d,rfl⟩
  exact (sampled h _).mpr d

theorem first (h : Ready x a) : FirstReport x a t ↔ ∃k,FirstCall x a k ∧ t=16*k+12 := by
  constructor
  · rintro ⟨d,q⟩
    obtain ⟨k,e,v⟩ := (exactTime h).mp d
    exact ⟨k,⟨e,fun j l b => q (16*j+12) (by omega) ((sampled h _).mpr b)⟩,v⟩
  rintro ⟨k,⟨d,p⟩,rfl⟩
  refine ⟨(sampled h _).mpr d,?_⟩
  intro s l b
  obtain ⟨j,e,v⟩ := (exactTime h).mp b
  exact p j (by omega) e

theorem quiet (h : Ready x a) : (∀t,¬Report x a t) ↔ ∀k,¬Call x a k := by
  constructor
  · exact fun e k d => e _ ((sampled h k).mpr d)
  intro d t e
  obtain ⟨k,u,_⟩ := (exactTime h).mp e
  exact d k u

theorem silent (a : Int) (t : Nat) : ¬Report (clock a 0) a t := by
  apply (quiet (pure a)).mpr _ t
  intro k
  rw [Call,orbit,clock,same (u:=0) (j:=1) (by omega) (by omega)]
  decide +kernel

end Rule30.Coupler.Flute
