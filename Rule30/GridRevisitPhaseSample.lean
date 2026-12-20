import Rule30.GridRevisitPhaseCounter

/-!
Read the register at one common date even when pulses arrive at
different times. At an earlier aligned date the clock writes AND.
At contact the same register writes NAND.
-/
namespace Rule30.Grid.Revisit.PhaseCounter
open HiddenTile
open HiddenFollow.Phase
open Ruler (frame)

variable {x : Row} {j : Int} {t u n s k a : Nat}

theorem window (h : Strip x (j-6) 6 (spin (value a) s))
    (g : ∀r,r<t → Border (frame x r) j (18+s+r))
    (e : s+u=34*n) (l : u=t ∨ u+7≤t) (p : State.low.On (frame x t) j) :
    In (frame x u) j (value (a+n)) ∧
    Out (frame x (u+7)) j (value (a+n)) (decide (u=t)) := by
  have b := aligned h (fun r q => g r (by omega)) e
  refine ⟨b,?_⟩
  rw [Ruler.add]
  rcases l with rfl|z
  · rw [decide_eq_true (by rfl : u=u)]
    exact fire b p
  rw [decide_eq_false (by omega : u≠t)]
  apply idle b
  intro k q
  rw [←Ruler.add]
  obtain ⟨v,r,w⟩ := g (u+k) (by omega)
  refine ⟨v,r,?_⟩
  rw [w,pair,pair,show (18+s+(u+k))%34=(18+k)%34 by omega]

theorem threshold (h : Strip x (j-6) 6 (spin (value a) (156*n)))
    (g : ∀r,r<t → Border (frame x r) j (18+156*n+r))
    (e : t+34*k=8684*n) (l : k≤n) (p : State.low.On (frame x t) j) :
    In (frame x (8650*n)) j (value (a+259*n)) ∧
    Out (frame x (8650*n+7)) j (value (a+259*n)) (decide (k=n)) := by
  have q := window (n:=259*n) (u:=8650*n) h g (by omega) (by omega) p
  rwa [show decide (8650*n=t)=decide (k=n) by simp only [decide_eq_decide];omega] at q

theorem fixed (h : Strip x (j-6) 6 (spin (value n) (156*n)))
    (g : ∀r,r<t → Border (frame x r) j (18+156*n+r))
    (e : t+34*k=8684*n) (l : k≤n) (p : State.low.On (frame x t) j) :
    run x (8650*n+7) (j+↑(8650*n:Nat)+1)=decide (k=n) := by
  have q := (threshold h g e l p).2.1
  rw [show value (n+259*n)=value 0 by apply Fin.ext;change (n+259*n)%4=0;omega,
      frame,show j-6+↑(8650*n+7:Nat)=j+↑(8650*n:Nat)+1 by omega,
      show hi (value 0)=false by decide,Bool.false_and,Bool.xor_false] at q
  exact q

end Rule30.Grid.Revisit.PhaseCounter
