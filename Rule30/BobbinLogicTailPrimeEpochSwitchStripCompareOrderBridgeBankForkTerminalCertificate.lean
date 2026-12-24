import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminal

/-! A spatial certificate for selecting the next period-doubling
register. Only one 16-tick period of a proposed strip, plus a
check of the terminal flip, needs to be replayed. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
open Carrier (ray Agree)
open Clock (Root Returns Tap)
open Plan.Packed (ones ones_bit)

def cover (y : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => cover y t ||| evolve y t

def strip (y i j : Nat) :=
  y.testBit 0 && decide (i<j) &&
  (word y 16 j == word y 0 j) &&
  ((cover y 16 &&& ones (j-1) ||| ones i) == ones (j-1)) &&
  ((evolve y 32).testBit j != (evolve y 16).testBit j)

def line (x y t i : Nat) := x.testBit 0 && (word x t (i+1) == word y t (i+1))

theorem hit (y t k : Nat) (h : (cover y t).testBit k=true) :
    ∃u : Nat,ray (tape y) u k=true := by
  induction t with
  | zero => simp [cover] at h
  | succ t ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    exact ⟨t,(atRay y t k).trans h⟩

theorem root (x : Nat) (h : x.testBit 0=true) : Root (tape x) :=
  ⟨fun r l => by rw [tape,if_pos l],by simpa [tape] using h⟩

structure Segment (y : Row) (i j : Nat) : Prop where
  order : i<j
  loop : Returns y ↑(j-1) 0 16
  highs : ∀r : Nat,i≤r → r<j-1 → ∃t : Nat,ray y t r=true
  terminal : Tap y 16 j

theorem verify (y i j : Nat) (e : strip y i j=true) : Segment (tape y) i j := by
  simp only [strip,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne] at e
  obtain ⟨⟨⟨⟨a,l⟩,q⟩,h⟩,f⟩ := e
  have b : Returns (tape y) (↑j-1) 0 16 := returns q
  have g : Returns (tape y) ↑(j-1) 0 16 := b.narrow (by omega)
  refine ⟨l,g,?_,?_⟩
  · intro r u v
    have c := congrArg (fun n : Nat => n.testBit r) h
    simp only [Nat.testBit_or,Nat.testBit_and,ones_bit,decide_eq_true v,
      decide_eq_false (show ¬r<i by omega),Bool.and_true,Bool.or_false] at c
    exact hit _ _ _ c
  obtain ⟨k,t⟩ := (root y a).clocks (by decide : 0<16)
  have r : k=j := by
    apply t.found (by decide) b
    rw [atRay,atRay]
    exact f
  rwa [←r]

theorem selects {x : Row} {y i j : Nat} (a : Root x) (h : Joined x (tape y) i)
    (e : strip y i j=true) : Tap x 16 j := by
  have b := verify _ _ _ e
  have g := fill h (show i≤j-1 from Nat.le_sub_one_of_lt b.order) (by decide : 0<16)
    b.loop b.highs
  obtain ⟨k,t⟩ := a.clocks (by decide : 0<16)
  rwa [←sameTap t b.terminal (by decide) g]

theorem certify {x y t i j : Nat} (a : line x y t i=true)
    (e : strip y i j=true) : Tap (tape x) 16 j := by
  simp only [line,Bool.and_eq_true,beq_iff_eq] at a
  have f := same a.2
  exact selects (root x a.1) ⟨t,fun r h => f r (by omega)⟩ e

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
