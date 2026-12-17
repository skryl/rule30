import Rule30.BobbinLogicReel

/-! Arbitrarily many pairs share one cubic-size timing program. The
program also supplies a chosen successor prefix. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel
open Action (act below rep)
open Drift (Sends flat convert)
set_option Elab.async false

def clock (r : Nat) := rep path r

theorem clock_size (r : Nat) : (clock r).length = 6*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [clock,rep,List.length_append,←clock,ih,Nat.mul_succ,Nat.add_comm]
    rfl

theorem continued (r m n : Nat) :
    Sends (clock r) (pair m n) (clock r) (pair (m+3*r) (n+3*r)) := by
  induction r with
  | zero => simp only [Nat.mul_zero,Nat.add_zero]; exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [clock,rep.back,←clock,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact ih.thenRun (wind ..)

abbrev Network := List (Nat × Nat)

def bank (data : Network) (r : Nat) :=
  data.flatMap (fun (m,n) => pair (m+3*r) (n+3*r))

theorem parallel (data : Network) (r : Nat) :
    Sends (clock r) (bank data 0) (clock r) (bank data r) := by
  induction data with
  | nil => exact Sends.empty _
  | cons x data ih =>
    obtain ⟨m,n⟩ := x
    simp only [bank,List.flatMap_cons,Nat.mul_zero,Nat.add_zero]
    exact (continued r m n).join ih

def front (s z : Tape) := convert (flat s.length) s z
def rear (t : Tape) := convert t (flat t.length) []

def load (s t z w : Tape) := State.mk 4 (front s z ++ w ++ rear t)

variable {s t u v : Tape}

theorem front_ok (s z : Tape) : Sends (flat s.length) (front s z) s z :=
  Drift.realizes _ _ _ (by rw [flat,List.length_replicate])

theorem rear_ok (t : Tape) : Sends t (rear t) (flat t.length) [] :=
  Drift.realizes _ _ _ (by rw [flat,List.length_replicate])

theorem cost (s t z : Tape) (h : s.length = t.length) :
    (front s z).length + (rear t).length ≤
      120*((s.length+1)/2)^3 + Drift.price s.length * z.length := by
  have a := Drift.size (flat s.length) s z (by rw [flat,List.length_replicate])
  have b := Drift.size t (flat t.length) [] (by rw [flat,List.length_replicate])
  rw [flat,List.length_replicate] at a
  rw [List.length_nil,Nat.mul_zero] at b
  rw [h,←flat] at a
  unfold front rear
  rw [h]
  omega

theorem loaded (h : Sends s u t v) (z : Tape) :
    turns (load s t z u) s.length = ⟨4,z ++ v⟩ := by
  have l : t.length = s.length := by rw [←h.1,Action.length]
  have w := ((front_ok s z).join h).join (rear_ok t)
  rw [l,List.append_nil] at w
  rw [load,Spool.held w.1,←Drift.flat,w.2]

theorem leading {a b c d : Tape} (h : act a (b ++ c) = d ++ t)
    (e : b.length = d.length) : act a b = d := by
  rw [Action.extend] at h
  exact (List.append_inj h (by rw [Action.length,e])).1

/-- The displayed word occurs on the actual run even if a later suffix of
the timing program releases a different continuation. -/
theorem checkpoint (r k : Nat) (e : k ≤ r)
    (h : Sends (clock k) u (clock k) v) (z : Tape) :
    let a := front (clock r ++ s) z
    let b := rear (clock r ++ t)
    turns ⟨4,a ++ u ++ b⟩ (6*k) =
      ⟨4,below a (flat (6*k)) ++ v ++ below b (clock k)⟩ := by
  have split (w : Tape) : clock r ++ w = clock k ++ (clock (r-k) ++ w) := by
    conv => lhs; rw [← Nat.add_sub_of_le e]
    rw [clock,rep.add,List.append_assoc]
    rfl
  have first := (front_ok (clock r ++ s) z).1
  have last := (rear_ok (clock r ++ t)).1
  rw [split s,List.length_append,clock_size k,Drift.flat.add] at first
  rw [split t,List.length_append,clock_size k,Drift.flat.add] at last
  have H : act (front (clock r ++ s) z) (flat (6*k)) = clock k := by
    rw [split s]
    exact leading first (by rw [flat,List.length_replicate,clock_size])
  have G : act (rear (clock r ++ t)) (clock k) = flat (6*k) := by
    rw [split t]
    exact leading last (by rw [flat,List.length_replicate,clock_size])
  dsimp only
  apply Eq.trans (Spool.held (m := 6*k) (by
    rw [←Drift.flat,Action.append,Action.append,H,h.1,G]))
  rw [←Drift.flat,Action.below.product,Action.below.product,Action.append,H,h.1,h.2]

theorem array (data : Network) (r k : Nat) (e : k ≤ r) (z : Tape) :
    let q := load (clock r) (clock r) z (bank data 0)
    turns q (6*k) =
      ⟨4,below (front (clock r) z) (flat (6*k)) ++ bank data k ++
        below (rear (clock r)) (clock k)⟩ := by
  simpa only [List.append_nil,load] using checkpoint r k e (s:=[]) (t:=[])
    (parallel data k) z

end Rule30.ForwardLoom.Bobbin.Fifo.Reel
