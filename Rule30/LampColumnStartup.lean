import Rule30.LampColumnTrace

/-!
The test runs at every ordinary tick, including transmission and
routing. Every possible start before the last router tick is excluded
by its first eight samples alone. For the final tick one must look
past the handoff.
-/
namespace Rule30.Quick.LampColumn

open Seven (base)
open Seven.Jump (time)
open LampRelay (initial choice address control station launch view)

set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 15000

private theorem quiet : ∀ q : Bool, ∀ t : Fin 7,
    ¬∀ i : Fin 8, tap i.val (base (t.val+i.val) (1+↑(station q))) := by decide +kernel

private theorem miss : ∀ p q : Bool, ∀ t : Fin 167,
    ¬∀ i : Fin 8, t.val+i.val<168 → t.val+i.val≠146 →
      tap i.val (sample p q (t.val+i.val)) := by decide +kernel

theorem observe {z : Row} {q : Bool} {t : Nat} (e : report (run (view q z) t))
    (i : Nat) (l : i<18) : tap i (run z (t+i) (1+↑(station q))) := by
  have y := e i l
  rw [←run_add,←LampRelay.shift,view,Int.add_comm] at y
  exact y

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) (q : Bool)

private theorem earlyMiss (t : Nat) (l : t+1<launch n) :
    ¬report (run (view q (initial n g a b u)) t) := by
  intro e
  have r : 4242≤time n := by unfold time;omega
  by_cases h : t<time n-147
  · apply quiet q ⟨t%7,by omega⟩
    intro i
    have z := observe e i.val (by omega)
    rw [tile _ _ _ _ _ _ (by omega),base,show (t+i.val)%7=(t%7+i.val)%7 by omega] at z
    exact z
  let s := t-(time n-147)
  have k : s<167 := by unfold launch at l;unfold s;omega
  apply miss (choice g a b) q ⟨s,k⟩
  intro i l m
  have z := observe e i.val (by omega)
  rw [show t+i.val=time n-147+(s+i.val) by unfold s;omega,
    trace _ _ _ _ _ _ _ l m] at z
  exact z

private theorem atSite (p : Bool) (z : Row) (i : Int) : z (↑(station p)+i)=view p z i := rfl

private theorem finalMiss (t : Nat) (l : t+1=launch n) :
    ¬report (run (view q (initial n g a b u)) t) := by
  intro e
  have h := LampRelay.ready n g a b u
  have r : 4242≤time n := by unfold time;omega
  by_cases eq : q=choice g a b
  · have z := observe e 16 (by decide)
    rw [show t+16=launch n+15 by omega,eq,Int.add_comm 1,atSite (choice g a b) (run (initial n g a b u) (launch n+15)),
      LampRelay.active,show 15=8*1+7 by decide,h.phase _ _ (by decide),
      edge,(h.stable _).at7.1] at z
    exact (by decide : ¬tap 16 false) z
  have j : (q=true ∧ choice g a b=false) ∨ (q=false ∧ choice g a b=true) := by
    cases v : choice g a b <;> cases q <;> simp_all
  rcases j with ⟨rfl,c⟩|⟨rfl,c⟩
  · have z := observe e 0 (by decide)
    rw [show t+0=time n-147+167 by unfold launch at l;omega,
      trace _ _ _ _ _ _ _ (by decide) (by decide),c] at z
    exact (by decide +kernel : ¬tap 0 (sample false true 167)) z
  have z := observe e 1 (by decide)
  rw [l,show (1:Int)+↑(station false)=↑(station (choice g a b))+(-6) by rw [c];decide,
    atSite (choice g a b) (run (initial n g a b u) (launch n))] at z
  have f := LampRelay.active n g a b u 0
  rw [Nat.add_zero] at f
  rw [f] at z
  exact (by decide : ¬tap 1 true) z

theorem startup (t : Nat) (l : t<launch n) :
    ¬report (run (view q (initial n g a b u)) t) := by
  rcases Nat.lt_or_eq_of_le (show t+1≤launch n from l) with m|m
  · exact earlyMiss n g a b u q t m
  exact finalMiss n g a b u q t m

end Rule30.Quick.LampColumn
