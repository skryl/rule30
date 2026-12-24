import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinEdge

/-! The guard literally receives the first command bit.
The second command bit arrives at the other input up to a
calibration independent of both the data pin and the old
memory. The register keeps its old value up to its own phase
on every preceding tick. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
open Carrier (ray)

def phase (y : Row) (j : Int) (t : Nat) := ray y t j ^^ y j

def bias (y : Row) (j : Int) (o : Bool) (t : Nat) (a : Bool) :=
  ray (send o a false y) t (j-2)

def nextBit (y : Row) (j : Int) (o : Bool) (t : Nat) (a b v : Bool) :=
  localRule (bias y j o t a ^^ b) a (phase y j t ^^ v)

variable {y : Row} {j : Int} {o : Bool} {t : Nat}

theorem old (h : ready y) (r : 58287<j) (g : quiet y j) (l : distance o j t)
    (a b v : Bool) (u : Nat) (s : u≤t) :
    ray (trial y j o a b v) u j=(phase y j u ^^ v) := by
  unfold distance at l
  rw [trial,ahead (right (putReady h r v) o a b) u _ (by omega),quietBit g,phase,
    Bool.xor_assoc]

theorem command (h : ready y) (g : quiet y j) (l : distance o j t)
    (a b v : Bool) :
    let x := trial y j o a b v
    ray x t (j-1)=a ∧ ray x t (j-2)=(bias y j o t a ^^ b) := by
  have f := (ignores (y:=y) (j:=j) o a b v).after t
  exact ⟨(f _ (Int.le_refl _)).trans (marker h g l a b),
    (f _ (by omega)).trans (value h l a b)⟩

theorem write (h : ready y) (r : 58287<j) (g : quiet y j) (l : distance o j t)
    (a b v : Bool) :
    ray (trial y j o a b v) (t+1) j=nextBit y j o t a b v := by
  obtain ⟨p,q⟩ := command h g l a b v
  rw [Carrier.advance,p,q,old h r g l a b v t (Nat.le_refl _)]
  rfl

theorem overwrite (h : ready y) (r : 58287<j) (g : quiet y j) (l : distance o j t)
    (b v : Bool) :
    let x := trial y j o true b v
    ray x (t+1) j=((!bias y j o t true) ^^ ray x 3 58287) := by
  dsimp only
  rw [write h r g l,trial,computed,Bool.true_and,nextBit]
  exact (show ∀c b v : Bool,localRule (c ^^ b) true v=((!c) ^^ b) by decide) _ _ _

theorem reversible (h : ready y) (r : 58287<j) (g : quiet y j) (l : distance o j t)
    (b v : Bool) :
    ray (trial y j o false b v) (t+1) j=((bias y j o t false ^^ phase y j t) ^^ b ^^ v) := by
  rw [write h r g l,nextBit]
  exact (show ∀c b p v : Bool,
    localRule (c ^^ b) false (p ^^ v)=((c ^^ p) ^^ b ^^ v) by decide) _ _ _ _

theorem arbitrary (h : ready y) (r : 58287<j) (g : quiet y j) (l : distance o j t)
    (f : Bool → Bool) :
    ∃a b : Bool,∀v : Bool,ray (trial y j o a b v) (t+1) j=f v := by
  by_cases w : f false=f true
  · refine ⟨true,(!bias y j o t true) ^^ f false,?_⟩
    intro v
    have k : f v=f false := by cases v <;> simp [w]
    rw [overwrite h r g l,trial,computed,Bool.true_and,k]
    exact (show ∀a b : Bool,(a ^^ (a ^^ b))=b by decide) _ _
  refine ⟨false,(bias y j o t false ^^ phase y j t) ^^ f false,?_⟩
  intro v
  have k : f v=(f false ^^ v) := by
    cases v
    · simp
    exact (show ∀a b : Bool,a≠b → b=(a ^^ true) by decide) _ _ w
  rw [reversible h r g l,k]
  exact (show ∀a b c : Bool,(a ^^ (a ^^ b) ^^ c)=(b ^^ c) by decide) _ _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
