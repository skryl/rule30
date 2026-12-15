import Rule30.TransitSingleTrail

/-!
A fixed sliding test with no input phase. At the first changed
bit the current eight-sample window ceases to have one zero.
The same test also covers every starting phase of the low register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall.Single
open Ruler
open Plan.Packed (pack pack_bit)

/-- Exactly one zero in this window. -/
def Clean (x : Row) (t : Nat) :=
  ∃ r : Fin 8, ∀ i : Fin 8, bit x (t+i.val)=decide (i.val≠r.val)

def Reports (x : Row) := ∃ t, ¬Clean x t

def FirstWindow (x : Row) (d : Nat) :=
  (¬Clean x d) ∧ ∀ t<d, Clean x t

theorem quiet (t : Nat) : Clean base t := by
  refine ⟨⟨(12-t%8)%8,by omega⟩,?_⟩
  intro i
  rw [baseline]
  apply decide_eq_decide.mpr
  dsimp
  omega

theorem Clean.steady {x : Row} {t : Nat} (a : Clean x t) (b : Clean x (t+1)) :
    ¬Change x t := by
  obtain ⟨r,u⟩ := a
  obtain ⟨s,v⟩ := b
  have step (i : Nat) (hi : i<7) : i+1=r.val ↔ i=s.val := by
    have e := u ⟨i+1,by omega⟩
    have f := v ⟨i,by omega⟩
    dsimp only at e f
    rw [show t+(i+1)=t+1+i by omega,f] at e
    have := decide_eq_decide.mp e
    omega
  have z : 0=r.val ↔ 7=s.val := by
    by_cases h : s.val<7
    · have := step _ h
      omega
    by_cases k : 0<r.val
    · have := step (r.val-1) (by omega)
      omega
    omega
  have e := u ⟨0,by decide⟩
  have f := v ⟨7,by decide⟩
  dsimp only at e f
  rw [Nat.add_zero] at e
  rw [show t+1+7=t+8 by omega] at f
  rw [Change,e,f]
  exact fun ne => ne (decide_eq_decide.mpr (not_congr z))

theorem window (i m : Nat) :
    FirstWindow (group (2^i*(2*m+1))) (lag i) := by
  have e := group.edge i m
  have z := lag.arrive i
  have g := (lag.bounds i).1
  have before (t : Nat) (ht : t<lag i) : Clean (group (2^i*(2*m+1))) t := by
    obtain ⟨r,a⟩ := quiet t
    refine ⟨r,fun j => ?_⟩
    exact ((e.after (t+j.val)).2 7 (by omega)).trans (a j)
  refine ⟨?_,before⟩
  intro h
  have a := before (lag i-1) (by omega)
  exact a.steady (by rwa [Nat.sub_add_cancel (by omega)]) (first i m).1

private def test (s : State) (i : Nat) :=
  (sweep 1 (pack (layout key s) 54) i).testBit (7-i)

private theorem sample {x : Row} {s : State} (a : Ready x key s) (i : Fin 8) :
    bit x i.val=test s i.val := by
  have h : Holds x 1 0 (pack (layout key s) 54) := by
    intro j
    rw [a,pack_bit,Nat.one_mul,Nat.add_zero]
    by_cases b : j<54
    · simp [b]
    simp [b,layout.blank key s j (by omega)]
  have e := h.after i.val (7-i.val)
  rw [frame,show (↑(7-i.val:Nat):Int)+↑i.val=7 by omega,Nat.one_mul,Nat.add_zero] at e
  exact e

set_option maxHeartbeats 1000000 in
private theorem choices : ∀ d b a c : Bool, ∀ r : Fin 8,
    (∀ i : Fin 8, test ⟨d,b,a,c⟩ i.val=decide (i.val≠r.val)) →
      (⟨d,b,a,c⟩ : State)=start := by decide +kernel

theorem initial {x : Row} {s : State} (a : Ready x key s) (h : Clean x 0) :
    s=start := by
  obtain ⟨r,e⟩ := h
  cases s with
  | mk d b p c =>
    apply choices d b p c r
    intro i
    rw [←sample a]
    simpa using e i

theorem exact (p : Registers) : Reports (build p) ↔ 0<rank p := by
  constructor
  · rintro ⟨t,h⟩
    apply Nat.lt_of_not_ge
    intro u
    rw [build,show rank p=0 by omega,snap,Nat.mul_zero,origin] at h
    exact h (quiet t)
  intro h
  by_cases e : p.raw=start
  · have k := splitRank p
    rw [e,show phase start=0 by decide,Nat.add_zero] at k
    obtain ⟨i,m,b⟩ := decompose (p.high/2) (by omega)
    rw [build,k,b]
    exact ⟨_,(window i m).1⟩
  exact ⟨0,fun g => e (initial (build.ready p) g)⟩

theorem pair (a : Fin 4) (b : Nat) :
    Reports (build (input a b)) ↔ a≠1 ∨ b≠0 := by
  rw [exact]
  have z : rank (input 1 0)=0 := by decide
  constructor
  · intro h
    by_cases v : a=1
    · right
      intro e
      rw [v,e,z] at h
      omega
    exact Or.inl v
  intro h
  apply Nat.lt_of_not_ge
  intro u
  have e : input a b=input 1 0 := rank.inj (by omega)
  have v := (input.exact a b).2
  have w := (input.exact a b).1
  rw [e,show (input 1 0).y=0 by decide] at v
  rw [e,show (input 1 0).x=1 by decide] at w
  exact h.elim (fun g => g w.symm) (fun g => g v.symm)

end Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall.Single
