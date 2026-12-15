import Rule30.HiddenTileLaunch

/-!
An incoming front through an arbitrarily long idle carrier. The clock and
the two low bits at each complete transit are fixed before contact.
-/
namespace Rule30.HiddenTile
open Ruler (frame)

theorem Ready.approach {x : Row} {j : Int} (h : Ready x j)
    {t : Nat} (ht : t<68) :
    ∀ i<j-78+2, frame x t i=lane false t (i-(j-78)) := by
  obtain ⟨f,i,hi,w⟩ := h.strip t (by omega)
  have c : (stage t).check (stage (t+1)) t=true := verified ⟨t,ht⟩
  have g := List.all_eq_true.mp c i (List.mem_range.mpr hi)
  rw [Stage.test,Bool.and_eq_true,decide_eq_true_eq] at g
  exact f.pair w g.1.1 g.1.2

theorem Loaded.place {x : Row} {d : Int} (h : Loaded x d false) (n : Nat) :
    Ready (frame x (68*(n+1))) (d-78*↑(n+1)) := by
  have g := h.launched.travel n
  rw [←Ruler.add] at g
  change Ready (frame x (68+68*n)) (d-78-78*↑n) at g
  rwa [show 68*(n+1)=68+68*n by omega,show d-78*↑(n+1)=d-78-78*↑n by omega]

theorem Loaded.approach {x : Row} {d : Int} (h : Loaded x d false) (n : Nat)
    {t : Nat} (lo : 68*n≤t) (hi : t<68*(n+1)) :
    ∀ i<d-78*↑(n+1)+2, frame x t i=lane false t (i-d) := by
  cases n with
  | zero =>
    have ht : t<delay false := by change t<68;omega
    obtain ⟨l,g⟩ := guard false ⟨t,ht⟩
    obtain ⟨f,w⟩ := h.strip t (by omega)
    intro i li
    rw [f.pair w l g i (by change i<d-78+2;omega),lane,lane]
    rw [show (i-(d-↑(distance false)))%26=(i-d)%26 by change (i-(d-78))%26=_;omega]
  | succ n =>
    let u := t-68*(n+1)
    have hv : u<68 := by unfold u;omega
    have e := (h.place n).approach hv
    intro i li
    have z := e i (by omega)
    rw [←Ruler.add,show 68*(n+1)+u=t by unfold u;omega] at z
    rw [z,lane,lane,clock,clock,show u%17=t%17 by unfold u;omega,
      show (i-(d-78*↑(n+1)-78))%26=(i-d)%26 by omega]

set_option maxHeartbeats 5000000 in
theorem tipTable : ∀ t : Fin 10, ∀ i : Fin (stage t.val).count,
    82 ≤ (stage t.val).width i.val ∧
    (((stage t.val).value i.val >>> 78) % (if t.val=9 then 16 else 4)) =
       (if t.val=9 then 12 else clock false t.val%4) := by
  decide +kernel

theorem Ready.tip {x : Row} {j : Int} (h : Ready x j) {t : Nat} (ht : t<10) :
    Strip (frame x t) j (if t=9 then 4 else 2) (if t=9 then 12 else clock false t%4) := by
  obtain ⟨i,hi,w⟩ := (h.strip t (by omega)).2
  obtain ⟨l,g⟩ := tipTable ⟨t,ht⟩ ⟨i,hi⟩
  change 82≤(stage t).width i at l
  change ((stage t).value i >>> 78) % (if t=9 then 16 else 4) =
      (if t=9 then 12 else clock false t%4) at g
  have a : Strip (frame x t) j 4 ((stage t).value i >>> 78) := by
    intro k hk
    rw [Nat.testBit_shiftRight,show j+↑k=j-78+↑(78+k) by omega]
    exact w _ (by omega)
  split <;> rename_i e
  · simp only [if_pos e] at g ⊢
    exact a.trim (by decide) g
  · simp only [if_neg e] at g ⊢
    exact a.trim (by decide) g

end Rule30.HiddenTile
