import Rule30.SuccinctWestPairJoin

/-! Nested binary repetitions of any physical slot sequence, with
exact installation on fixed tails and a detector proof on that row. -/
namespace Rule30.Succinct.West.Wave.Pair
open Dock (alarm)
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Rule30.run

variable {w z : Word} {a : Inputs}

theorem Holds.same (h : Holds w a) (q : z.expand=w.expand) : Holds z a := by
  constructor
  · rw [←Word.length,q,Word.length,h.1]
  intro k i l r
  rw [←h.2 k i l r,Word.bit,Word.bit,Word.exact_lookup,Word.exact_lookup,q]

theorem Holds.repeat (h : Holds w a) (n : Nat) :
    Holds (.copies n w) (List.replicate n a).flatten := by
  induction n with
  | zero =>
    rw [List.replicate_zero,List.flatten_nil]
    exact empty.same rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons]
    apply (h.join ih).same
    simp only [Word.expand,List.replicate_succ,List.flatten_cons]
    have q (m : Nat) :
        (List.replicate m w.expand).flatten++w.expand =
          w.expand++(List.replicate m w.expand).flatten := by
      induction m with
      | zero => simp
      | succ m ih => rw [List.replicate_succ,List.flatten_cons,List.append_assoc,ih]
    exact (q n).symm

theorem Holds.install (h : Holds w a) (k : Nat) :
    (boot k w).row west eastTail=lay k a := by
  have l : (boot k w).start=boundary (k+a.length) := by rw [boot,widthAt,←h.1]
  have r : (boot k w).start+↑(boot k w).body.width=boundary k := by
    simp [boot]
  funext i
  by_cases b : i<boundary (k+a.length)
  · have j := (boot k w).before west eastTail (boundary (k+a.length)-i-1).toNat
    rw [l,before (k+a.length),
      show boundary (k+a.length)-1-↑(boundary (k+a.length)-i-1).toNat=i by omega] at j
    exact j.trans (past k a i b).symm
  by_cases c : i<boundary k
  · have u : (i-(boot k w).start).toNat<(boot k w).body.width := by omega
    have j := (boot k w).inside west eastTail _ u
    rw [l,show boundary (k+a.length)+↑(i-boundary (k+a.length)).toNat=i by omega] at j
    exact j.trans (h.2 k i (by omega) c)
  have j := (boot k w).after west eastTail (i-boundary k).toNat
  rw [r,after k,show boundary k+↑(i-boundary k).toNat=i by omega] at j
  exact j.trans (future k a i (by unfold boundary at c;omega)).symm

theorem Holds.detector (h : Holds w a) (k : Nat) :
    alarm.eventually ((boot k w).row west eastTail) ↔ ∃p∈a,full p=false := by
  rw [h.install,scan]

def tape : Inputs → Word
  | [] => .lit []
  | (u,v)::xs => .join (tape xs) (tile u v)

theorem compile (a : Inputs) : Holds (tape a) a := by
  induction a with
  | nil => exact empty
  | cons p a ih => exact (single p.1 p.2).join ih

theorem size (a : Inputs) : (tape a).code.length=189*a.length+5 := by
  induction a with
  | nil =>
    simp only [tape,Word.code,List.length_nil,List.length_append,List.length_cons,number_length]
    rw [Nat.log2_zero]
  | cons p a ih =>
    rcases p with ⟨u,v⟩
    rw [tape,Word.code,List.length_cons,List.length_cons,List.length_append,ih,cost,
      List.length_cons]
    omega

end Rule30.Succinct.West.Wave.Pair
