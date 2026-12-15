import Rule30.CyclicScanOverrideRun

/-! Exclude every earlier seven-tick match during the last hot
traversal. This sharpens the single-column result to the first match,
including on the one-cell override. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

namespace Column

theorem coordinate (x : Row) (t : Nat) :
    seen x t ↔ hit (frame x t) (-19-↑t) := by
  simp only [seen,hit,←Ruler.add]
  constructor <;> intro h k
  · rw [frame,show (-19:Int)-↑t+6-↑k.val+↑(t+k.val)= -13 by omega]
    exact h k
  have p := h k
  rw [frame,show (-19:Int)-↑t+6-↑k.val+↑(t+k.val)= -13 by omega] at p
  exact p

set_option maxHeartbeats 4000000 in
private theorem distant : ∀ m : Fin 9, 0<m.val → ∀ u : Fin 68, 10*m.val+u.val<84 →
    code ((2^78*(table middle u.val).low+body middle u.val) >>>
      (149-10*m.val-u.val))=false := by
  decide +kernel

private theorem finalBits : ∀ t : Fin 42, ¬ ∀ k : Fin 7,
    (table middle (t.val+k.val)).low.testBit (77-(t.val+k.val))=decide (k.val=3) := by
  decide +kernel

theorem past {x : Row} {j : Int} {bs : List Piece} {m t : Nat}
    (h : Hot x j (Balance.blanks m++middle::bs)) (l : t<68*m) :
    ¬hit (frame x t) (j-10*↑m-7-↑t) := by
  induction m generalizing x j t with
  | zero => omega
  | succ m ih =>
    rw [Balance.blanks,List.replicate_succ,List.cons_append] at h
    by_cases k : 68≤t
    · have b := ih h.next (t:=t-68) (by omega)
      rw [←Ruler.add,show cost middle+(t-68)=t by change 68+(t-68)=t;omega,
        show j-↑(span middle)-10*↑m-7-↑(t-68)=j-10*↑(m+1)-7-↑t by
          change j-78-10*↑m-7-↑(t-68)=j-10*↑(m+1)-7-↑t;omega] at b
      exact b
    obtain ⟨c,g⟩ := h.strip t (by change t≤68;omega)
    change Cold (frame x t) (j-78) (0+t) (Balance.blanks m++middle::bs) at c
    rw [Nat.zero_add] at c
    by_cases far : 84≤10*(m+1)+t
    · apply exclude c _ _ (by omega)
      rw [width_append,(Balance.plain _).1,width,show span middle=78 by rfl];omega
    have low : Strip (frame x t) (j-78-78) 78 (body middle t) := by
      cases m with
      | zero => exact c.1
      | succ m =>
        rw [Balance.blanks,List.replicate_succ,List.cons_append,Cold] at c
        exact c.1
    have hi : Strip (frame x t) (j-78) (80-t) (table middle t).low :=
      Balance.common (by omega) g
    have s : Strip (frame x t) (j-78-78) (78+(80-t))
        (2^78*(table middle t).low+body middle t) := join low hi (parts middle t).1
    intro bad
    have e := within s (by omega) (by omega) bad
    rw [show (j-10*↑(m+1)-7-↑t-(j-78-78)).toNat=149-10*(m+1)-t by omega] at e
    have q := distant ⟨m+1,by omega⟩ (by dsimp;omega) ⟨t,by omega⟩ (by dsimp;omega)
    exact Bool.false_ne_true (q.symm.trans e)

theorem last {x : Row} {j : Int} {bs : List Piece} {t : Nat}
    (h : Hot x j (middle::bs)) (l : t<42) : ¬hit (frame x t) (j-7-↑t) := by
  intro e
  apply finalBits ⟨t,l⟩
  intro k
  have z := k.isLt
  have a := Balance.common (show t+k.val<68 by omega)
    (h.strip (t+k.val) (by change _≤68;omega)).2
  have p := a (77-(t+k.val)) (by omega)
  have b := e k
  rw [←Ruler.add,show j-7-↑t+6-↑k.val=j-↑(span middle)+↑(77-(t+k.val)) by
    rw [show span middle=78 by rfl];omega,p] at b
  exact b

end Column

end Rule30.CyclicScan
