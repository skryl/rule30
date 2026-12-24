import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankCross

/-! Choose a contact that exposes the earlier bit after the
necessary flight time. It only uses the other assigned bits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Cross
open Carrier (Agree ray)
open Trio (bit)

def compatible (i j : Nat) := i<j ∧ tap i%2=tap j%2

def delay (i j : Nat) := (tap j-tap i-2)/2

def seek (f g : Nat → Bool) (u : Nat) : Nat → Nat
  | 0 => u
  | k+1 => if f u=g u then seek f g (u+1) k else u

def first (t i j : Nat) (w : Nat → Bool) :=
  seek (signal t i j w false) (signal t i j w true) (delay i j) (tap j)-delay i j

def depart (t i j : Nat) (w : Nat → Bool) (k : Nat) :=
  t+(first t i j w+span j*k)

def adjustment (t i j : Nat) (w : Nat → Bool) :=
  Projection.correction t i w (first t i j w)

def decision (t i j : Nat) (w : Nat → Bool) :=
  signal t i j w false (first t i j w+delay i j)

def mask (t i j : Nat) (w : Nat → Bool) :=
  adjustment t i j w ^^ decision t i j w

variable {x : Row} {t i j u : Nat} {w : Nat → Bool} {b r : Bool}

theorem space (g : compatible i j) : tap j=tap i+2*delay i j+2 := by
  have a : tap i<tap j := taller defect g.1
  have l := g.2
  unfold delay
  omega

private theorem finds {f g : Nat → Bool} {k : Nat}
    (a : ∃v : Nat,u≤v ∧ v<u+k ∧ f v≠g v) :
    let v := seek f g u k
    u≤v ∧ v<u+k ∧ f v≠g v := by
  induction k generalizing u with
  | zero => obtain ⟨v,l,h,_⟩ := a;omega
  | succ k ih =>
    dsimp only
    rw [seek]
    split
    · rename_i e
      obtain ⟨v,l,h,z⟩ := a
      have y : u≠v := by rintro rfl;contradiction
      obtain ⟨b,c,q⟩ := ih (u:=u+1) ⟨v,by omega,by omega,z⟩
      exact ⟨by omega,by omega,q⟩
    exact ⟨Nat.le_refl _,by omega,by assumption⟩

theorem firstChoice (l : i<j) (t : Nat) (w : Nat → Bool) :
    first t i j w<tap j ∧
    signal t i j w false (first t i j w+delay i j)≠
      signal t i j w true (first t i j w+delay i j) := by
  obtain ⟨a,b,g⟩ := finds (separates l t w (delay i j))
  rw [first,Nat.sub_add_cancel a]
  exact ⟨by omega,g⟩

theorem low (a : input x t i j w b r) (u k : Nat) :
    Agree (↑(tap j)-1) (ray x (t+(u+span j*k))) (ray x (t+u)) := by
  have f : Clock.Returns x (↑(tap j)-1) (t+u) (span j) := unchanged a u
  rw [←Nat.add_assoc]
  exact f.times k

theorem live (a : input x t i j w b r) (l : i<j) (k : Nat) :
    bit x (tap i) (depart t i j w k)=(b ^^ adjustment t i j w) := by
  have z : tap i<tap j := taller defect l
  exact (low a (first t i j w) k _ (by omega)).trans (operand a l _)

theorem writeControl (a : input x t i j w b r) (l : i<j) (k : Nat) :
    source x (depart t i j w k+delay i j) (tap j)=(b ^^ decision t i j w) := by
  rw [depart,show t+(first t i j w+span j*k)+delay i j=
    t+(first t i j w+delay i j+span j*k) by omega]
  have e := control a (first t i j w+delay i j)
  apply Eq.trans ((low a (first t i j w+delay i j) k _ (by omega)).trans e)
  cases b with
  | false => exact (Bool.false_xor _).symm
  | true =>
    exact (show ∀x y : Bool,x≠y → y=(true ^^ x) by decide) _ _ (firstChoice l t w).2

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Cross
