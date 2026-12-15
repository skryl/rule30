import Rule30.HiddenTileIvyRimResult

/-! An unedited rotating table. Deletions alternate with double
writes for m pairs, followed by one more deletion. The next
instruction is another deletion at the beginning of the table. -/
namespace Rule30.HiddenTile.Ivy.Rim.Wrap
open Fifo (line table feed)

def program (m : Nat) : CTS.Program where
  size := 2*m+1
  positive := by omega
  rules i := if i.val%2=0 then [] else [true,true]

def full (k : Nat) := decide (k%2=0)

variable {x : Row} {m k : Nat}

theorem rule (m k : Nat) :
    table (program m) k=if (k%(2*m+1))%2=0 then [] else [true,true] := rfl

theorem alternating (a : k≤2*m+1) :
    line (program m) [true,true] k=if full k then [true,true] else [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fifo.tick,ih (by omega),rule,Nat.mod_eq_of_lt (by omega : k<2*m+1),full,full]
    by_cases e : k%2=0
    · rw [if_pos e,decide_eq_true e,decide_eq_false (by omega)]
      rfl
    rw [if_neg e,decide_eq_false e,decide_eq_true (by omega)]
    rfl

theorem exhausted (m : Nat) : Fifo.Ended (program m) [true,true] (2*m+2) := by
  intro k
  by_cases h : k≤2*m+1
  · rw [alternating h]
    split <;> simp <;> omega
  have e : line (program m) [true,true] (2*m+2)=[] := by
    rw [show 2*m+2=2*m+1+1 by omega,Fifo.tick,alternating (Nat.le_refl _),
      rule,Nat.mod_self,full,decide_eq_false (by omega)]
    rfl
  exact iff_of_true (Fifo.line.done e (by omega)) (by omega)

theorem unary (m : Nat) : Fifo.Unary (program m) [true,true] := by
  intro k
  by_cases h : k≤2*m+1
  · rw [alternating h]
    split <;> simp [Fifo.unary]
  exact Or.inl ((exhausted _ _).mpr (by omega))

theorem pulses (g : Loaded x (program m) [true,true]) (a : k<2*m+2) :
    Safe (run x) k (full k) := g.safe (unary m).fits (alternating (by omega))

theorem failure (g : Loaded x (program m) [true,true]) :
    Break (run x) (feed (program m)) (2*m+2) ∧
    FirstLoss (run x) (2*m+1) (mark 1) ∧ Open (run x) (2*m+2) true := by
  have e := g.halts (unary m) (exhausted m)
  have q := e.loss (Fifo.cyclic _) (show (program m).size≤2*m+2 by change 2*m+1≤2*m+2;omega)
  rw [show (program m).size=2*m+1 by rfl,show 2*m+2-(2*m+1)=1 by omega] at q
  have a := g.gate (unary m) (2*m+2)
  rw [decide_eq_true ((exhausted m _).mpr (Nat.le_refl _))] at a
  exact ⟨e,q,a⟩

theorem earlier (g : Loaded x (program m) [true,true]) (a : k≤m) :
    Break (drop x (2*k)) (feed (program m)) (2*k+1) := by
  apply (g.deletion (unary m) _ _).1
  · rw [alternating (by omega),full,decide_eq_true (by omega)];rfl
  rw [rule,Nat.mod_eq_of_lt (by omega : 2*k<2*m+1),if_pos (by omega)]

theorem experiment (m : Nat) :
    ∃e : Encoding,pins e ∧
      (let x := e.row [true,true]
       (∀k,queue (run x) k=line (program m) [true,true] k) ∧
       (∀k,k<2*m+2 → Safe (run x) k (full k)) ∧
       FirstLoss (run x) (2*m+1) (mark 1) ∧ Open (run x) (2*m+2) true ∧
       ∀k,k≤m → Break (drop x (2*k)) (feed (program m)) (2*k+1)) := by
  obtain ⟨e,a,h⟩ := installation (program m)
  have g := h [true,true]
  exact ⟨e,a,g.tape (unary m).fits,fun _ => pulses g,(failure g).2.1,
    (failure g).2.2,fun _ => earlier g⟩

end Rule30.HiddenTile.Ivy.Rim.Wrap
