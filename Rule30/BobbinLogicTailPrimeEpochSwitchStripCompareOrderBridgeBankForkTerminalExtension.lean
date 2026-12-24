import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalWrites

/-! Only four literal inputs vary. The early decision works
with an arbitrary eastern suffix starting immediately beyond
its first outlet. A suffix beyond both outlets preserves all
branches and recurring command equations. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
open Carrier (ray Agree)
open Clock (Root Tap)

private theorem single (u : Bool) (k n : Nat) (g : n≠k) :
    (u.toNat <<< k).testBit n=false := by
  rw [Nat.testBit_shiftLeft]
  by_cases e : k≤n
  · rw [decide_eq_true e,Bool.true_and]
    have a : u.toNat<2^1 := by cases u <;> decide
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [decide_eq_false e,Bool.false_and]

theorem fixed (a b c d : Bool) (j : Int) (p : j≠482607) (q : j≠482606)
    (r : j≠603581) (s : j≠603578) :
    input a b c d j=input false false false false j := by
  rw [input,input,tape,tape]
  split
  · rfl
  simp only [code,pins,Nat.testBit_or,single _ 482607 j.toNat (by omega),
    single _ 482606 j.toNat (by omega),single _ 603581 j.toNat (by omega),
    single _ 603578 j.toNat (by omega)]

private theorem base {x y : Row} {i : Int} (a : Root y) (b : Agree i x y) (l : 0≤i) : Root x :=
  ⟨fun j h => (b _ (by omega)).trans (a.blank _ h),(b _ l).trans a.high⟩

theorem independent {x : Row} {a b c d : Bool}
    (h : Agree 482609 x (input a b c d)) (f : (a || b)=true) : Tap x 16 527724 := by
  have r := configured a b c d
  have v : first x=false :=
    (h.after 3 482609 (by decide)).trans ((values a b c d).1.trans (by rw [f];rfl))
  exact west (base r.rooted h (by decide))
    (fun j l => (h.after 3 _ (by omega)).trans (r.lower j l)) v

theorem extend {x : Row} {a b c d : Bool} (h : Agree 603583 x (input a b c d)) :
    Ready x ∧ first x=(!(a || b)) ∧ second x=(c && d) := by
  have r := configured a b c d
  have v : first x=first (input a b c d) := h.after 3 482609 (by decide)
  have e : second x=second (input a b c d) := h.after 8 603583 (by decide)
  obtain ⟨p,q⟩ := values a b c d
  refine ⟨⟨base r.rooted h (by decide),?_,?_⟩,v.trans p,e.trans q⟩
  · exact fun j l => (h.after 3 _ (by omega)).trans (r.lower _ l)
  intro g j l
  exact (h.after 8 _ (by omega)).trans (r.upper (v.symm.trans g) _ l)

theorem chosen {x : Row} {a b c d : Bool} (h : Agree 603583 x (input a b c d)) :
    Tap x 16 (address a b c d) := by
  obtain ⟨r,p,q⟩ := extend h
  have z := switch r
  rw [destination,p,q] at z
  rw [address]
  cases a <;> cases b <;> exact z

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
