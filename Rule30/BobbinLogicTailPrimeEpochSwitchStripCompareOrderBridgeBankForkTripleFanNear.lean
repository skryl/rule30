import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanCarry

/-! Both parities have an emitter carrying the computed
distinction within three ticks. It is ray 87867 itself or
one of its two very near successors. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
open Carrier (ray)

def near (b : Bool) (u : Nat) :=
  if b then (if u%2=0 then 3 else 1) else 0

theorem nearby (b : Bool) (u : Nat) : near b u≤3 := by
  unfold near
  split
  · split <;> omega
  decide

private theorem table : ∀b : Bool,∀v : Fin 32,
    let d := near b v.val
    state (v.val+d) (point b+2*d)≠state (v.val+d+16) (point b+2*d) := by decide +kernel

theorem opposite (b : Bool) (u : Nat) (l : settled≤u) :
    let d := near b u
    let i := emitter b d
    Trio.bit base i (u+d)≠Trio.bit base i (u+d+16) := by
  have e := table b ⟨u%32,by omega⟩
  have h := nearby b u
  have g : near b (u%32)=near b u := by unfold near;rw [show u%32%2=u%2 by omega]
  dsimp only at e ⊢
  have a : point b+2*near b u≤size := by
    have v : point b≤2 := by cases b <;> decide
    unfold size
    omega
  rw [g,state,state,show (u%32+near b u)%32=(u+near b u)%32 by omega,
    show (u%32+near b u+16)%32=(u+near b u+16)%32 by omega] at e
  rw [Trio.bit,Trio.bit,emitter,Int.natCast_add]
  change cell (u+near b u) (point b+2*near b u)≠cell (u+near b u+16) (point b+2*near b u)
  rw [physical _ a _ (by unfold settled at l;omega),
    physical _ a _ (by unfold settled at l;omega)]
  exact e

def signal (b : Bool) (u : Nat) (r s z : Bool) :=
  Trio.bit (Packed.encode r s z) (emitter b (near b u)) (u+near b u)

theorem distinct (b : Bool) (u : Nat) (l : settled≤u) (r s : Bool) :
    signal b u r s false≠signal b u r s true := by
  let v := 4*phase r s false
  have h : 4*phase r s true=v+16 := by unfold v phase;simp;omega
  have e := opposite b (v+u) (by omega)
  have y : near b (v+u)=near b u := by
    unfold near
    rw [show (v+u)%2=u%2 by unfold v;omega]
  dsimp only at e
  rw [y] at e
  rw [signal,signal,same,same,Trio.bit,Trio.bit,←Carrier.add,←Carrier.add,h,
    show v+16+(u+near b u)=v+u+near b u+16 by omega,←Nat.add_assoc]
  exact e

theorem through (b : Bool) (u : Nat) (l : settled≤u) (r s : Bool) (k : Nat) :
    ∃m : Bool,∀z : Bool,signal b u r s z=(answer r s z k ^^ m) := by
  have q := distinct b u l r s
  refine ⟨answer r s false k ^^ signal b u r s false,?_⟩
  intro z
  rw [computed,computed,Packed.prior,Packed.prior]
  cases z
  · rw [←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  exact (show ∀w z p q : Bool,p≠q →
    q=(true ^^ w ^^ z ^^ (false ^^ w ^^ z ^^ p)) by decide) _ _ _ _ q

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
