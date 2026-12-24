import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerSource

/-! All newly guaranteed permanent taps lie strictly beyond both
visited addresses. Every earlier possible guard fires at arbitrarily
late times, including the guard at the far address. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
open Carrier (ray)

theorem highVisit (q : Bool) (s : Nat) :
    ∃n : Nat,s<n ∧ stored q n=true ∧ turn (n+1)=true := by
  cases q
  · refine ⟨4*(s+1)+2,by omega,?_,?_⟩
    · rw [stored,if_neg (by omega)];rfl
    rw [turn,decide_eq_true (by omega)]
  refine ⟨4*(s+1),by omega,?_,?_⟩
  · rw [stored,if_pos (by omega)]
  rw [turn,decide_eq_true (by omega)]

theorem highStrip {x : Row} (h : Valid x true 0) (i : Nat) (l : 58287≤i) (r : i<229337) :
    ∃u : Nat,ray x (delay 0+u) i=true := by
  have g := verify _ _ _ (accepted true)
  have a : i<dest true-1 := r
  obtain ⟨s,b⟩ := g.highs i l a
  have f := period g i (s/16) (s%16) (by omega)
  rw [Nat.mod_add_div,b] at f
  exact ⟨s%16,(readAt h _ _ l (by omega) (by omega)).trans f.symm⟩

variable (a b c d : Bool) (e : Row)

theorem high (s i : Nat) (l : 58287≤i) (r : i<229338) :
    ∃t : Nat,s≤t ∧ ray (four a b c d e) t i=true := by
  obtain ⟨n,g,z,w⟩ := highVisit (bit a b c d) s
  have p : 0<n := by omega
  have u : s≤span*n := by rw [duration];omega
  by_cases j : i<229337
  · have h := Merge.valid a b c d e n p
    rw [z] at h
    obtain ⟨t,v⟩ := highStrip h i l j
    rw [release,←Carrier.add] at v
    exact ⟨_,by omega,v⟩
  have f := Merge.contact a b c d e n p w
  rw [z,instruction,if_pos rfl] at f
  have gate := f.1
  rw [board,←Carrier.add] at gate
  rw [show i=229337 by omega]
  exact ⟨_,by rw [Nat.mul_succ];omega,gate⟩

theorem beyond (n : Nat) :
    229338<58287+rank (outlet a b c d e) half (n+1) := by
  let x := outlet a b c d e
  let j := rank x half (n+1)
  have h : 0<j := (tap (base a b c d e) n).pos
  change 229338<58287+j
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨t,l,f⟩ := high a b c d e (span+age x half (n+1)) (58287+j-1) (by omega) (by omega)
  have v := silent (base a b c d e) (n+1) (t:=t-span) (by change age x half (n+1)≤t-span;omega)
  rw [outlet,original,Nat.add_sub_of_le (by omega)] at v
  change ray (four a b c d e) t (58287+(↑j-1))=false at v
  rw [show (58287:Int)+(↑j-1)=↑(58287+j-1:Nat) by omega,f] at v
  contradiction

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
