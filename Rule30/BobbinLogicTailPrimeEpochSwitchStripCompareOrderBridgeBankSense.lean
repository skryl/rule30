import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRun

/-! Two neighboring rays determine one more ray to the west per
tick of shared history. The next site's update signal therefore
distinguishes every lower assignment, including on a different orbit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
open Carrier (ray)

def samePair (x y : Row) (s t : Nat) (j : Int) (n : Nat) :=
  ∀u : Nat,u<n → ray x (s+u) j=ray y (t+u) j ∧
    ray x (s+u) (j+1)=ray y (t+u) (j+1)

theorem samePair.back {x y : Row} {s t n : Nat} {j : Int}
    (h : samePair x y s t j (n+1)) : samePair x y s t (j-1) n := by
  intro u l
  obtain ⟨a,b⟩ := h u (by omega)
  have f := (h (u+1) (by omega)).2
  rw [←Nat.add_assoc,←Nat.add_assoc,Carrier.advance,Carrier.advance,
    show j+1-2=j-1 by omega,Int.add_sub_cancel,a,b,localRule,localRule,Bool.xor_left_inj] at f
  rw [Int.sub_add_cancel]
  exact ⟨f,a⟩

theorem samePair.recover {x y : Row} {s t n : Nat} {j : Int}
    (h : samePair x y s t j n) (a : 0<n) (i : Int) (l : i≤j+1) (b : j-↑n<i) :
    ray x s i=ray y t i := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,c⟩ := h 0 (by omega)
    by_cases f : i=j+1
    · rw [f];exact c
    by_cases d : i=j
    · rw [d];exact a
    exact ih h.back (by omega) (by omega) (by omega)

theorem observed {x y : Row} {t n : Nat} {w : Nat → Bool} {q : Bool}
    (hx : installed x t n w q) (hy : installed y t n w (!q)) (u : Nat)
    (j : Int) (l : ↑(tap n)≤j+1) :
    ¬samePair x y (t+u) (t+u) j ((j-↑(tap n)).toNat+1) := by
  intro e
  have a : get x t n u=get y t n u :=
    e.recover (by omega) _ (by omega) (by omega)
  have g := persist hx hy u
  rw [a,Bool.xor_self] at g
  cases q <;> contradiction

theorem different {x y : Row} {t n : Nat} {w v : Nat → Bool} {q b : Bool}
    (hx : installed x t n w q) (hy : installed y t n v b)
    (i : Nat) (l : i<n) (e : w i≠v i) :
    ∃u : Nat,u<tap n ∧ pulse t n w u≠pulse t n v u := by
  apply Classical.byContradiction
  intro z
  have g : samePair x y t t (↑(tap n)-2) (tap n) := by
    intro u r
    have a : pulse t n w u=pulse t n v u :=
      Classical.byContradiction (fun f => z ⟨u,r,f⟩)
    rw [show (↑(tap n):Int)-2+1=↑(tap n)-1 by omega,
      below hx,below hy,follows hx u _ (by omega),follows hy u _ (by omega)]
    exact ⟨a,rfl⟩
  have p : tap i<tap n := taller defect l
  have r := g.recover (by omega) (tap i) (by omega) (by omega)
  rw [lower hx i l,lower hy i l] at r
  exact e r

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
