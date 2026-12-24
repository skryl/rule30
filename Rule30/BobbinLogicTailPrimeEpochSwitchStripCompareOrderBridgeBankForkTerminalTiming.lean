import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCertificate

/-! Give a common observation schedule independent of the
chosen branch. Each interval of 16 ticks extends the agreed
prefix by at least one more cell. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
open Carrier (ray Agree)
open Clock (Root Returns Tap)

variable {x y : Row} {i j n t : Nat}

theorem timedStep (e : Agree ↑i (ray x (16*n)) (ray y (16*n)))
    (a : Returns y ↑i 0 16) (g : ∃u : Nat,ray y u i=true) :
    Agree (↑(i+1)) (ray x (16*(n+1))) (ray y (16*(n+1))) := by
  obtain ⟨u,b⟩ := g
  have h : ray y (u%16) i=true := by
    have c := ((a.later (Nat.zero_le (u%16))).times (u/16)) i (Int.le_refl _)
    rw [Nat.mod_add_div] at c
    exact c.symm.trans b
  have r : ray y (u%16+16*n) i=true :=
    (((a.later (Nat.zero_le (u%16))).times n) i (Int.le_refl _)).trans h
  exact remain (reset (remain e (show 16*n≤u%16+16*n by omega)) r) (by omega)

theorem timedFill (e : Agree ↑i (ray x 16) (ray y 16))
    (l : i≤j) (a : Returns y ↑j 0 16)
    (g : ∀k : Nat,i≤k → k<j → ∃u : Nat,ray y u k=true) :
    Agree ↑j (ray x (16*(j-i+1))) (ray y (16*(j-i+1))) := by
  induction l with
  | refl => simpa using e
  | step l ih =>
    rename_i k
    have kk : i≤k := l
    have b : Returns y ↑k 0 16 := a.narrow (by omega)
    rw [show k+1-i+1=k-i+1+1 by omega]
    exact timedStep (ih b (fun r u f => g r u (by omega))) b (g k l (by omega))

theorem period (s : Segment y i j) (k r u : Nat) (l : k<j) :
    ray y (u+16*r) k=ray y u k :=
  ((s.loop.later (Nat.zero_le u)).times r) k (by omega)

theorem read (s : Segment y i j) (e : Agree ↑i (ray x t) (ray y t))
    (l : t≤16) (k r u : Nat) (a : k<j) (b : j-i≤r) :
    ray x (u+16*r) k=ray y u k := by
  have f := s.order
  have c := timedFill (remain e l) (show i≤j-1 by omega) s.loop s.highs
  exact (remain c (show 16*(j-1-i+1)≤u+16*r by omega) _ (by omega)).trans
    (period s k r u a)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
