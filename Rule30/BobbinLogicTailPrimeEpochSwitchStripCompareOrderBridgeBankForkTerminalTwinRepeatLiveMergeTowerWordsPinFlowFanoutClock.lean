import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutBatch
import Rule30.BobbinLogicTailPrimeEpochSwitchScanSpacing

/-! A permanent difference on top of a common lower prefix
makes the two prefixes through the source exact phase shifts
of one another. Neither row needs any condition farther east. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
open Carrier (ray Agree)
open Clock (Returns)
open Rule30.WriteChain.Bank.Degree (Word)

structure Coupled (x y : Row) (h : Int) (s k : Nat) : Prop extends Source x y h s k where
  same : ∀t : Nat,s≤t → Agree (h-1) (ray x t) (ray y t)

variable {x y : Row} {h : Int} {s k t : Nat}

theorem positive (p : Coupled x y h s k) : 0<k := by
  cases k with
  | zero =>
    have e := p.flip s (Nat.le_refl _)
    simp at e
  | succ k => omega

theorem swap (p : Coupled x y h s k) : Coupled y x h s k := by
  refine ⟨⟨fun u l => Ne.symm (p.different u l),?_⟩,
    fun u l i e => (p.same u l i e).symm⟩
  intro u l
  exact (show ∀a b c d : Bool,a≠b → c≠d → c=(!a) → d=(!b) by decide) _ _ _ _
    (p.different u l) (p.different (u+2*k) (by omega)) (p.flip u l)

theorem guard (p : Coupled x y h s k) (l : s≤t) : ray x t (h-1)=false := by
  have e := p.different (t+1) (by omega)
  rw [Carrier.advance,Carrier.advance,←p.same t l (h-2) (by omega),
    ←p.same t l (h-1) (Int.le_refl _)] at e
  exact (show ∀a b c d : Bool,localRule a b c≠localRule a b d → b=false
    by decide) _ _ _ _ e

theorem shifted (p : Coupled x y h s k) (l : s≤t) :
    Agree h (ray x (t+2*k)) (ray y t) := by
  have e (u : Nat) (f : s≤u) : ray x (u+2*k) h=ray y u h := by
    rw [p.flip u f]
    exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ (p.different u f)
  intro i r
  by_cases g : i=h
  · subst i;exact e t l
  let d := (h-1-i).toNat
  have a : i+↑d=h-1 := by unfold d;omega
  have b : ray (ray x (2*k)) t i=ray y t i := by
    apply Flow.lower d
    intro u f w
    rw [←Carrier.add,Nat.add_comm _ u,a,show h-1+1=h by omega,
      guard p (by omega),guard (swap p) (by omega),e _ (by omega)]
    exact ⟨rfl,rfl⟩
  rwa [←Carrier.add,Nat.add_comm _ t] at b

theorem period (p : Coupled x y h s k) : Returns x h s (4*k) := by
  intro i l
  rw [show s+4*k=s+2*k+2*k by omega,
    shifted p (by omega) _ l,shifted (swap p) (by omega) _ l]

theorem gate (o : Bool) (y : Row) :
    Coupled (drive o y false) (drive o y true) 58287 span span := by
  refine ⟨source o y,?_⟩
  intro u l
  have e : 32≤span := by decide
  exact earlierCells o y u (by omega)

theorem memory {m n : Nat} (w : Word) (l : n<m) :
    Coupled (change m w n false) (change m w n true) (slot n) 0 (width half n) := by
  refine ⟨direct w l,?_⟩
  intro u _ i g
  exact ((putLow (loaded m w) (slot n) false).after u i g).trans
    ((putLow (loaded m w) (slot n) true).after u i g).symm

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
