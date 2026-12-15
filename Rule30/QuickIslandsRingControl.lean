import Rule30.QuickIslandsRingProgram
import Rule30.Front

/-! Site zero reveals both control bits and distinguishes the
handoff from every regular operation. This gives uniqueness
for a finite program and the age of its full row. -/
namespace Rule30.Quick.Islands.Ring

variable {p q : Script} {v u : Bool} {x : Row} {o : Op}

theorem begin (h : armed (o::p) v x) : x 0=true := by
  obtain ⟨x,g,rfl⟩ := h
  rw [west,Op.west,phase,together,start]
  cases e : o.first
  · rw [if_neg (by decide),idle,together,pair,together]
    exact (rest_quiet g).legal.pin _ 0 (by decide)
  rw [if_pos rfl,changeBit,together]
  exact (switch_quiet g).legal.pin _ 0 (by decide)

theorem test_pin (h : armed (o::p) v x) : run x 64 0=(!o.second) := by
  unfold armed at h
  rw [west,Op.west,phase,together] at h
  have a := (Islands.write _ h).2
  rw [together,test] at a
  rw [show 64=60+4 by decide,run_add]
  cases e : o.second
  · rw [e,if_neg (by decide),together,idle,together,pair,together] at a
    obtain ⟨y,g,r⟩ := a
    rw [r]
    exact (rest_quiet g).legal.pin _ 4 (by decide)
  rw [e,if_pos rfl,together] at a
  obtain ⟨y,g,r⟩ := a
  rw [r]
  exact (Seven.Mixer.contract .emit g).legal.pin _ 4 (by decide)

theorem unique (h : armed p v x) (a : armed q u x) : p=q := by
  induction p generalizing q v u x with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q =>
      have f : x 0=false := (pins h 0).1
      rw [begin a] at f;contradiction
  | cons b p ih =>
    cases q with
    | nil =>
      have f : x 0=false := (pins a 0).1
      rw [begin h] at f;contradiction
    | cons c q =>
      have m := Bool.not_inj ((arrival h).symm.trans (arrival a))
      have n := Bool.not_inj ((test_pin h).symm.trans (test_pin a))
      have z : b=c := by
        cases b;cases c
        simp_all only [Op.mk.injEq,and_self]
      rw [z,ih (execute h).1 (execute a).1]

private def dead : Row := fun _ => false

private theorem tip (p : Script) : Rightmost (initial p) dead 10 := by
  constructor
  · change (seed false).testBit 9≠false
    rw [sample];decide
  intro i hi
  obtain ⟨j,rfl,h⟩ : ∃ j : Nat,i=1+↑j ∧ 10≤j := ⟨(i-1).toNat,by omega,by omega⟩
  rw [initial,Decade.east,sample]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x2a8<2^10)
    (Nat.pow_le_pow_right (by decide) h))

private theorem end_at (p : Script) (t : Nat) :
    Rightmost (run (initial p) t) dead (10+↑t) := by
  have a : run dead t=dead := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  have b := (tip p).after t
  rwa [a] at b

theorem distinct {m n : Nat} (e : run (initial p) m=run (initial q) n) :
    p=q ∧ m=n := by
  have a := end_at p m
  rw [e] at a
  have := a.unique (end_at q n)
  have g : m=n := by omega
  subst n
  refine ⟨?_,rfl⟩
  by_cases b : initial p=initial q
  · have h := load p
    rw [b] at h
    exact unique h (load _)
  exact False.elim (run_ne_of_bounded (r:=10) b
    (fun i l => ((tip p).2 i l).trans ((tip q).2 i l).symm) m e)

end Rule30.Quick.Islands.Ring
