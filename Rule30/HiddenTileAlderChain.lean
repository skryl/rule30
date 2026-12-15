import Rule30.HiddenTileAlderTrial

/-! Iteration of two-command stages with exact all-time reports.
The terminal alternating stripe closes the detector forever. -/
namespace Rule30.HiddenTile.Alder
open Restart (Matches Bar)

open Birch (stripe)
abbrev Job := Bool × Bool × Bool

def hit (b d : Bool) (t : Nat) := t=4852 ∧ b≠d

def chain : List Job → Row
  | [] => stripe
  | e::es => plant e.1 e.2.1 e.2.2 (chain es)

def State (es : List Job) (x : Row) := Matches x (chain es) 5000

def timeline : List Job → Nat → Prop
  | [],_ => False
  | e::es,t => if t<period then hit e.2.1 e.2.2 t else timeline es (t-period)

set_option exponentiation.threshold 5000 in
theorem evenBit (i : Nat) (l : i<4999) :
    stars.testBit i=decide ((-10+↑i:Int)%2=0) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases u : i<2
    · rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> decide +kernel
    have e : stars>>>2=stars%2^4998 := by decide +kernel
    have z := congrArg (fun a : Nat => a.testBit (i-2)) e
    dsimp only at z
    rw [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,decide_eq_true (by omega),
      Bool.true_and,show 2+(i-2)=i by omega] at z
    rw [z,ih _ (by omega) (by omega),
      show (-10+↑(i-2:Nat):Int)%2=(-10+↑i:Int)%2 by omega]

theorem warm (es : List Job) : Warm (chain es) := by
  cases es with
  | nil =>
    refine ⟨_,_,?_,terminal⟩
    intro i l
    exact (evenBit i l).symm
  | cons e es =>
    refine ⟨_,_,?_,windows e.1 e.2.1⟩
    intro i l
    rw [chain,plant,if_neg (by omega),Reed.start,Reed.row,goal,Nat.add_comm,
      show 1024=2^10 by rfl,Nat.testBit_two_pow_mul_add _ (by decide)]
    by_cases g : i<10
    · rw [if_pos g,if_pos (by omega)]
      exact (show ∀ k : Fin 10,
        Reed.west 0 (-1-(-10+↑k.val:Int)).toNat=(686:Nat).testBit k.val
        by decide +kernel) ⟨i,g⟩
    rw [if_neg (by omega),if_neg g,show (-10+↑i:Int).toNat=i-10 by omega]

variable {es rs : List Job} {x : Row} {e : Job}

theorem State.ready (s : State (e::es) x) : Ready x e.1 e.2.1 e.2.2 (chain es) := s

theorem State.next (s : State (e::es) x) : State es (run x period) := s.ready.trial.next

theorem State.blank (s : State [] x) (t : Nat) : ¬detector.fires (run x t) := by
  have a : Bar x 0 (-4-↑t) (-4) := by
    intro i _ l
    rw [run,s i (by omega),chain,stripe]
  have h := a.move (by decide) t (-4) (by omega) (by omega)
  rw [Nat.zero_add] at h
  exact blocked h

theorem State.reports (s : State (e::es) x) (t : Nat) (l : t<period) :
    detector.fires (run x t) ↔ hit e.2.1 e.2.2 t := s.ready.trial.report (warm es) t l

theorem State.complete (s : State es x) (t : Nat) :
    detector.fires (run x t) ↔ timeline es t := by
  induction es generalizing x t with
  | nil => exact iff_of_false (s.blank _) id
  | cons e es ih =>
    rw [timeline]
    split
    · exact s.reports t ‹_›
    rename_i g
    conv => lhs; rw [show t=period+(t-period) by omega,run_add]
    exact ih s.next _

theorem State.after (s : State (rs++es) x) :
    State es (run x (period*rs.length)) := by
  induction rs generalizing x with
  | nil => simpa using s
  | cons e rs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add]
    rw [List.cons_append] at s
    exact ih s.next

theorem State.slot (s : State (rs++e::es) x) (t : Nat) (l : t<period) :
    detector.fires (run x (period*rs.length+t)) ↔ hit e.2.1 e.2.2 t := by
  rw [run_add]
  exact s.after.reports t l

theorem State.finished (s : State es x) (t : Nat) (l : period*es.length≤t) :
    ¬detector.fires (run x t) := by
  have h : State (es++[]) x := by simpa using s
  rw [show t=period*es.length+(t-period*es.length) by omega,run_add]
  exact h.after.blank _

end Rule30.HiddenTile.Alder
