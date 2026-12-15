import Rule30.HiddenTileIvyDelay

/-! An unedited run survives a complete table return and loses
its final item on the last instruction of the second pass.
The site-zero clock is still correct on every earlier test. -/
namespace Rule30.HiddenTile.Ivy.Fifo.Drain
open Twig (Strike)

def program (n : Nat) : CTS.Program where
  size := n+1
  positive := by omega
  rules i := if i.val<n then [true] else []

def contents (n k : Nat) :=
  if k<n+1 then [true,true] else if k<2*(n+1) then [true] else []

variable {x : Row} {n k : Nat}

theorem rule (n k : Nat) : table (program n) k=if k%(n+1)<n then [true] else [] := rfl

theorem guarded (n : Nat) : Guarded (program n) := by
  intro k
  rw [rule]
  split <;> exact ⟨rfl,by simp⟩

theorem tape (n k : Nat) : line (program n) [true,true] k=contents n k := by
  induction k with
  | zero => rw [contents,if_pos (by omega)];rfl
  | succ k ih =>
    rw [tick,ih,contents,contents,rule]
    by_cases a : k<n+1
    · rw [Nat.mod_eq_of_lt a,if_pos a]
      by_cases b : k<n
      · rw [if_pos b,if_pos (by omega)];rfl
      rw [if_neg b,if_neg (by omega),if_pos (by omega)]
      rfl
    rw [if_neg a,if_neg (show ¬k+1<n+1 by omega)]
    by_cases c : k<2*(n+1)
    · rw [if_pos c,Nat.mod_eq_sub_mod (show n+1≤k by omega),
        Nat.mod_eq_of_lt (show k-(n+1)<n+1 by omega)]
      by_cases b : k+1<2*(n+1)
      · rw [if_pos (by omega),if_pos b];rfl
      rw [if_neg (by omega),if_neg b];rfl
    rw [if_neg c,if_neg (show ¬k+1<2*(n+1) by omega)]
    rfl

theorem plain (n : Nat) : Unary (program n) [true,true] := by
  intro i
  rw [tape,contents]
  split
  · exact Or.inr (Or.inr rfl)
  split <;> simp [unary]

theorem twoPass (n : Nat) : Ended (program n) [true,true] (2*(n+1)) := by
  intro i
  rw [tape,contents]
  split
  · exact iff_of_false (by decide) (by omega)
  split
  · exact iff_of_false (by decide) (by omega)
  exact iff_of_true rfl (by omega)

theorem clock (g : Loaded x (program n) [true,true]) :
    let L := 194945*(n+1)
    run x (2*L+24483) 0≠run x (L+24483) 0 ∧
    ∀t,L≤t → t<2*L+24483 → run x t 0=run x (t-L) 0 := by
  have a := g.clockStart (plain n) (by decide) (twoPass n)
  dsimp only at a ⊢
  rw [show (program n).size=n+1 by rfl,Nat.max_eq_left (by omega),
    show 194945*(2*(n+1))=2*(194945*(n+1)) by omega,
    show 2*(194945*(n+1))+24483-194945*(n+1)=194945*(n+1)+24483 by omega] at a
  exact a

theorem experiment (n : Nat) :
    ∃e : Encoding,
      let x := e.row [true,true]
      let L := 194945*(n+1)
      (∀k,read (run x) k=contents n k) ∧
      (∀k,occupied x k ↔ k<2*(n+1)) ∧
      (∀t,emptyAt (run x) 0 t ↔ ∃q,t=anchor q+65 ∧ 2*(n+1)≤q) ∧
      run x (2*L+24483) 0≠run x (L+24483) 0 ∧
      ∀t,L≤t → t<2*L+24483 → run x t 0=run x (t-L) 0 := by
  obtain ⟨e,g,_⟩ := installation (program n)
  have a := g [true,true]
  refine ⟨e,fun k => (a.all (plain n).fits k).trans (tape n k),?_,?_,clock a⟩
  · intro k
    rw [a.present (plain n).fits,tape,contents]
    split
    · exact iff_of_true rfl (by omega)
    split
    · exact iff_of_true rfl (by omega)
    exact iff_of_false (by decide) (by omega)
  intro t
  rw [a.exhaustion (plain n).fits]
  apply exists_congr
  intro q
  exact and_congr_right (fun _ => twoPass n q)

end Rule30.HiddenTile.Ivy.Fifo.Drain
