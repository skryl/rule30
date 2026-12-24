import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicOutput

/-! The result is copied simultaneously to arbitrarily many
disjoint three-cell gates. They have one common old value
for all four inputs. A single polarity works everywhere. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
open Carrier (ray)

def writes (x : Bool → Bool → Row) (g : Bool → Bool → Bool)
    (h : Int) (r count : Nat) :=
  ∃t p : Nat,0<p ∧ ∃f : Nat → Int,∃old polarity : Bool,
    (∀i : Nat,i<count → h+↑r≤f i) ∧
    (∀i j : Nat,i<j → j<count → f i+4≤f j) ∧
    ∀n i : Nat,i<count → ∀a b : Bool,
      let u := t+p*n
      ray (x a b) u (f i)=old ∧ ray (x a b) (u+1) (f i)=(polarity ^^ g a b)

theorem broadcast (r count : Nat) : writes seed q 29 r count := by
  obtain ⟨t,p,l,f,old,polarity,g,d,z⟩ :=
    Fanout.transmit (w:=refRow) coupled single r (count+1)
  let start := (f count).toNat
  refine ⟨t+p*start,p,l,f,old,polarity,fun i e => g i (by omega),
    fun i j a b => d i j a (by omega),?_⟩
  intro n i u a b
  have h := d i count u (by omega)
  have v := Nat.le_mul_of_pos_left start l
  have w (s : Nat) (e : p*start≤s) : f i≤edge s := by
    unfold edge
    unfold start at v e
    omega
  have j := (z (start+n) i (by omega)).2 (q a b)
  rw [Nat.mul_add,←Nat.add_assoc] at j
  dsimp only
  rw [interior _ _ _ _ (w _ (by omega)),interior _ _ _ _ (w _ (by omega))]
  exact j

theorem firstPin (i : Int) (l : i≠5) : seed true true i=seed false true i := by
  by_cases h : i=6
  · subst i;rw [(pins _ _).2,(pins _ _).2]
  rw [free _ _ i l h,free _ _ i l h]

theorem inputs {u : Nat} {j : Int} {old polarity : Bool}
    (e : ∀a b : Bool,ray (seed a b) u j=old ∧
      ray (seed a b) (u+1) j=(polarity ^^ q a b)) :
    Decision (seed true true) (seed false true) 5 u j ∧
    Decision (seed false false) (seed false true) 6 u j := by
  constructor
  · apply decision firstPin
    rw [fresh,(e true true).1,(e false true).1,(e true true).2,(e false true).2]
    cases old <;> cases polarity <;> decide
  apply decision single
  rw [fresh,refRow,refRow,(e false false).1,(e false true).1,(e false false).2,(e false true).2]
  cases old <;> cases polarity <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
