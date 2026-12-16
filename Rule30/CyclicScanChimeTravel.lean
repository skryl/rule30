import Rule30.CyclicScanChimeEdge

/-! During the entire final traversal, the word starts at just one offset on an early pulse. It is excluded even on windows crossing the terminal time on the tied branch. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

set_option maxHeartbeats 10000000 in
theorem distant : ∀n : Fin 2, ∀m : Fin 10, 2≤m.val → ∀t : Fin 68,
    10*m.val+t.val<95+2*n.val →
    code ((2^78*(table middle t.val).low+body middle t.val) >>>
      (156+2*n.val-10*m.val-t.val))=false := by decide +kernel

theorem travel {x : Row} {j : Int} {m n t : Nat}
    (h : Hot x j (Balance.blanks m)) (e : n<2) (l : t<68*m) :
    hit (frame x t) (j-10*↑m+2*↑n-↑t) ↔ n=0 ∧ t+1=68*m := by
  induction m generalizing x j t with
  | zero => omega
  | succ m ih =>
    rw [Balance.blanks,List.replicate_succ] at h
    by_cases k : 68≤t
    · have a := ih h.next (t:=t-68) (by omega)
      rw [←Ruler.add,show cost middle+(t-68)=t by change 68+(t-68)=t;omega,
        show j-↑(span middle)-10*↑m+2*↑n-↑(t-68)=j-10*↑(m+1)+2*↑n-↑t by
          change j-78-10*↑m+2*↑n-↑(t-68)=j-10*↑(m+1)+2*↑n-↑t;omega] at a
      rw [a]
      omega
    by_cases v : m=0
    · subst m
      rw [show j-10*↑(0+1:Nat)+2*↑n-↑t=j-10+2*↑n-↑t by omega,terminal h e (by omega)]
      omega
    suffices ¬hit (frame x t) (j-10*↑(m+1)+2*↑n-↑t) by
      exact ⟨fun g => (this g).elim,fun g => by omega⟩
    obtain ⟨c,g⟩ := h.strip t (by change _≤68;omega)
    change Cold (frame x t) (j-78) (0+t) (Balance.blanks m) at c
    rw [Nat.zero_add] at c
    by_cases far : 95+2*n≤10*(m+1)+t
    · apply exclude c _ _ (by omega)
      rw [(Balance.plain _).1];omega
    have low : Strip (frame x t) (j-78-78) 78 (body middle t) := by
      cases m with
      | zero => omega
      | succ m =>
        rw [Balance.blanks,List.replicate_succ,Cold] at c
        exact c.1
    have hi : Strip (frame x t) (j-78) (80-t) (table middle t).low :=
      Balance.common (by omega) g
    have s : Strip (frame x t) (j-78-78) (78+(80-t))
        (2^78*(table middle t).low+body middle t) := join low hi (parts middle t).1
    intro bad
    have z := within s (by omega) (by omega) bad
    rw [show (j-10*↑(m+1)+2*↑n-↑t-(j-78-78)).toNat=156+2*n-10*(m+1)-t by omega] at z
    have q := distant ⟨n,e⟩ ⟨m+1,by omega⟩ (by dsimp;omega) ⟨t,by omega⟩ (by dsimp;omega)
    exact Bool.false_ne_true (q.symm.trans z)

end Rule30.CyclicScan.Chime
