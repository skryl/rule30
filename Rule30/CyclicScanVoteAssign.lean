import Rule30.CyclicScanVoteInstall

/-! The same preloaded continuation supports every assignment
of all three sites. Changing one pin means a literal one-cell edit. -/
namespace Rule30.CyclicScan.Vote
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def assign (x : Row) (j : Int) (p : Pins) (e : Bool) : Row := fun i =>
  if i=j-13 then p.1 else if i=j-10 then p.2 else if i=j then e else x i

theorem assign.outside (x : Row) (j : Int) (p : Pins) (e : Bool) (i : Int) (l : i<j-13) :
    assign x j p e i=x i := by simp [assign,show i≠j-13 by omega,show i≠j-10 by omega,
      show i≠j by omega]

variable {x y : Row} {j : Int} {p : Pins} {e : Bool}

private theorem touch : ∀ a b c d : Bool, ∀ i : Fin 31, i.val≠19 → i.val≠22 →
    (word (a,b) false).testBit i.val=(word (c,d) false).testBit i.val := by decide +kernel

theorem Ready.reassign (h : Ready x j (lay j p y) e) (q : Pins) (f : Bool) :
    Ready (Vote.assign x j q f) j (lay j q y) f := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [Vote.assign]
    by_cases u : i=j-13
    · rw [if_pos u,u,lay,if_neg (by omega),show (j-13-(j-32)).toNat=19 by omega,
        (pins _ _).1]
    rw [if_neg u]
    by_cases v : i=j-10
    · rw [if_pos v,v,lay,if_neg (by omega),show (j-10-(j-32)).toNat=22 by omega,
        (pins _ _).2.1]
    rw [if_neg v,if_neg (by omega),h.1 _ l,lay,lay]
    split
    · rfl
    exact touch p.1 p.2 q.1 q.2 ⟨(i-(j-32)).toNat,by omega⟩
      (by dsimp only;omega) (by dsimp only;omega)
  · rw [Vote.assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),h.2.1]
  rw [Vote.assign,if_neg (by omega),if_neg (by omega),if_pos rfl]

theorem Ready.same (h : Ready x j (lay j p y) e) : assign x j p e=x := by
  funext i
  rw [assign]
  split
  next g => rw [g,h.read.1]
  split
  next g => rw [g,h.read.2.1]
  split
  next g => rw [g,h.read.2.2]
  rfl

theorem Ready.single (h : Ready x j (lay j p y) e) :
    assign x j (!p.1,p.2) e=CyclicBank.edit x (j-13) ∧
    assign x j (p.1,!p.2) e=CyclicBank.edit x (j-10) ∧
    assign x j p (!e)=CyclicBank.edit x j := by
  obtain ⟨a,b,c⟩ := h.read
  refine ⟨?_,?_,?_⟩ <;> funext i <;> rw [assign,CyclicBank.edit]
  all_goals
    by_cases u : i=j-13
    · subst i
      simp only [a,↓reduceIte,if_neg (show j-13≠j-10 by omega),
        if_neg (show j-13≠j by omega)]
    by_cases v : i=j-10
    · subst i
      simp only [b,↓reduceIte,if_neg (show j-10≠j-13 by omega),
        if_neg (show j-10≠j by omega)]
    by_cases w : i=j
    · subst i
      simp only [c,↓reduceIte,if_neg (show j≠j-13 by omega),if_neg (show j≠j-10 by omega)]
    simp only [if_neg u,if_neg v,if_neg w]

end Rule30.CyclicScan.Vote
