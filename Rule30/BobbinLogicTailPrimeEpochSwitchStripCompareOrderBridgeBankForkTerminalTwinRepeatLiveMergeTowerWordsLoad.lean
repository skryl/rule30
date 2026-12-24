import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsRoutes

/-! Convert any assigned word into an initial row. All such
rows are phases of one orbit. With a fixed offset u every
cell below the origin is independent of the word and width.
The entire infinite sequence of register addresses is unchanged. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
open Carrier (ray Agree)
open Clock (Tap Returns)
open Rule30.WriteChain.Bank.Degree (Word)

def chosen (x : Row) (p m u : Nat) (w : Word) := mark x p (age x p m+u) w m

def load (x : Row) (p m u : Nat) (w : Word) := ray x (chosen x p m u w)

def blocks (x : Row) (p m : Nat) := (rank x p m-1)*2^m

theorem duration (x : Row) (p m : Nat) : age x p m=p*blocks x p m := by
  rw [age,width,blocks,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm (rank x p m-1)]

theorem whenLoaded (x : Row) (p m u : Nat) (w : Word) :
    ∃k : Nat,chosen x p m u w=u+p*k := by
  obtain ⟨k,e⟩ := offset x p (age x p m+u) w m
  refine ⟨blocks x p m+k,?_⟩
  rw [chosen,e,duration,Nat.mul_add]
  omega

variable {x : Row} {p q m u : Nat}

theorem westPhase (h : Base x p) (u k : Nat) : Agree (-1) (ray x (u+p*k)) (ray x u) :=
  (h.west.later (Nat.zero_le u)).times k

theorem west (h : Base x p) (m u : Nat) (w : Word) :
    Agree (-1) (load x p m u w) (ray x u) := by
  obtain ⟨k,f⟩ := whenLoaded x p m u w
  rw [load,f]
  exact westPhase h u k

theorem current (h : Base x p) (m u : Nat) (w : Word) (i : Nat) (l : i<m) :
    load x p m u w (rank x p i)=w i :=
  assigned h (Nat.le_add_right _ _) w i l

theorem after (s : Nat) (g : Returns x (↑m-1) u q) :
    Returns (ray x s) (↑m-1) u q := by
  intro i l
  rw [←Carrier.add,←Carrier.add,←Nat.add_assoc]
  exact g.later (Nat.le_add_left _ _) i l

theorem laterTap (s : Nat) (h : Tap x q m) : Tap (ray x s) q m := by
  refine ⟨h.pos,h.le,after s h.prior,?_,?_⟩
  · intro i l
    rw [←Carrier.add,←Carrier.add,←Nat.add_assoc]
    exact h.cycle.later (Nat.le_add_left _ _) i l
  intro t l
  rw [←Carrier.add,←Carrier.add,←Nat.add_assoc,h.flip _ (by omega)]

theorem sameRank (h : Base x p) (s n : Nat) :
    rank (ray x s) p n=rank x p n := by
  cases n with
  | zero => rfl
  | succ n =>
    have g := tap (Tower.later h s) n
    have v := laterTap s (tap h n)
    have a := g.outside v.prior
    have b := v.outside g.prior
    omega

theorem unchanged (h : Base x p) (m u : Nat) (w : Word) (n : Nat) :
    rank (load x p m u w) p n=rank x p n := sameRank h _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
