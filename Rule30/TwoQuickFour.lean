import Rule30.TwoQuickSparse

/-!
Four consecutive dark cells at sites 0 through 3 give a complete
instruction simulation with the same finite encoding.
-/
namespace Rule30.Two.Quick.Sparse
open Rule30.Quick.Islands

def Aligned (r : Row) := ∀ t, four.fires (run r t) ↔ watch.fires (run r (t+1))

theorem Aligned.tail {r : Row} (a : Aligned r) (k : Nat) : Aligned (run r k) := by
  intro t
  rw [←run_add,←run_add,←Nat.add_assoc]
  exact a _

theorem later {r : Row} {c : Config PC} (a : View c r) (z : ¬stopped program c) :
    ¬watch.fires (run r 0) := by
  obtain ⟨_,l,_,s⟩ := advance a z
  exact s 0 l

theorem last_step {r : Row} {c : Config PC} (a : View c r) (z : ¬stopped program c)
    (l : stopped program (Two.step program c)) : ¬watch.fires (run r 1) := by
  cases a with
  | start x y => cases y <;> contradiction
  | first _ _ _ _ => contradiction
  | @down _ _ n _ _ => cases n <;> contradiction
  | @pay _ _ _ v _ => cases v <;> contradiction
  | pay2 _ | pay3 _ | restore _ _ | sink _ | stop _ => contradiction
  | @up _ _ m e v _ =>
    by_cases b : amount v m e=0 <;> simp [stopped,Two.step,program,up,b] at l
  | last h =>
    rw [h.pulse]
    omega

local instance (c : Config PC) : Decidable (stopped program c) := by unfold stopped;infer_instance

def matchRow (c : Config PC) (r : Row) :=
  if stopped program c then four.eventually r else View c r ∧ Aligned r

theorem continueFour {r : Row} {c : Config PC} (a : View c r) (u : Aligned r)
    (z : ¬stopped program c) :
    ∃ k, 0<k ∧ matchRow (Two.step program c) (run r k) ∧
      ∀ j<k, ¬four.fires (run r j) := by
  by_cases l : stopped program (Two.step program c)
  · refine ⟨1,by decide,?_,?_⟩
    · rw [matchRow,if_pos l]
      obtain ⟨t,q⟩ := (simulation.correct (x:=r) (c:=c) a).mp ⟨1,l⟩
      have b : 2≤t := by
        cases t with
        | zero => exact False.elim (later a z q)
        | succ t =>
          cases t with
          | zero => exact False.elim (last_step a z l q)
          | succ => omega
      refine ⟨t-2,?_⟩
      rw [←run_add,u _,show 1+(t-2)+1=t by omega]
      exact q
    intro j w
    rw [u _,show j+1=1 by omega]
    exact last_step a z l
  obtain ⟨k,p,h,s⟩ := advance a z
  refine ⟨k,p,?_,?_⟩
  · rw [matchRow,if_neg l]
    exact ⟨h,u.tail _⟩
  intro j w
  rw [u _]
  by_cases i : j+1<k
  · exact s _ i
  rw [show j+1=k by omega]
  exact later h l

def fourSim : Realizes program four where
  Rel := matchRow
  finish {c r} a h := by rwa [matchRow,if_pos h] at a
  advance {c r} a h := by
    rw [matchRow,if_neg h] at a
    exact continueFour a.1 a.2 h

theorem correctFour (x y : Nat) :
    Halts (Two.step program) (stopped program) (source x y) ↔
      four.eventually (encoding.row (input x y)) := by
  apply fourSim.correct
  change matchRow (source x y) (encoding.row (input x y))
  rw [encoded,matchRow,if_neg (by simp [stopped,program,source] : ¬stopped program (source x y))]
  exact ⟨.start x y,four_iff (installed x y)⟩

end Rule30.Two.Quick.Sparse
