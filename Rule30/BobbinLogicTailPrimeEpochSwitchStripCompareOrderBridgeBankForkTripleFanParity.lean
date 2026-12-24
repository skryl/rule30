import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanFunctions8

/-! A complementary return after a multiple of 32 forces a
three-input interaction among eight fixed phases. There are at
most four candidate ticks at the start of each 32-tick block. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave

def fold (w : Nat → Bool) (t : Nat) :=
  ((w t ^^ w (t+16)) ^^ (w (t+4) ^^ w (t+20))) ^^
  ((w (t+8) ^^ w (t+24)) ^^ (w (t+12) ^^ w (t+28)))

def change (w : Nat → Bool) (t : Nat) := w t ^^ w (t+1)

private theorem mix {a b c d x y : Bool} (e : x=(a ^^ b)) (g : y=(c ^^ d)) :
    (x ^^ y)=(a ^^ c ^^ (b ^^ d)) := by
  rw [e,g]
  exact (show ∀a b c d : Bool,(a ^^ b ^^ (c ^^ d))=(a ^^ c ^^ (b ^^ d)) by decide) _ _ _ _

theorem difference (w : Nat → Bool) (t : Nat) :
    fold (change w) t=(fold w t ^^ fold w (t+1)) := by
  simp only [fold,change,Nat.add_assoc,Nat.reduceAdd]
  apply mix <;> apply mix <;> apply mix <;> rfl

private theorem adjacent : ∀a b c d e f g h j : Bool,
    (((a ^^ e) ^^ (b ^^ f)) ^^ ((c ^^ g) ^^ (d ^^ h)))=
    (((b ^^ f) ^^ (c ^^ g)) ^^ ((d ^^ h) ^^ (e ^^ j))) → a=j := by decide +kernel

theorem block (w : Nat → Bool) (u : Nat)
    (a : ∀t : Nat,u≤t → t<u+4 → fold (change w) t=false) :
    w u=w (u+32) := by
  have e (t : Nat) (l : u≤t) (b : t<u+4) : fold w t=fold w (t+1) := by
    have g := a t l b
    rw [difference] at g
    exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ g
  have g : fold w u=fold w (u+4) := by
    rw [e u (by omega) (by omega),e (u+1) (by omega) (by omega),
      e (u+2) (by omega) (by omega),e (u+3) (by omega) (by omega)]
  simp only [fold,Nat.add_assoc,Nat.reduceAdd] at g
  exact adjacent _ _ _ _ _ _ _ _ _ g

private theorem joined (w : Nat → Bool) (u m : Nat)
    (a : ∀k : Nat,k<m → ∀v : Nat,v<4 → fold (change w) (u+32*k+v)=false) :
    w u=w (u+32*m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ih (fun i l => a i (by omega)),Nat.mul_succ,←Nat.add_assoc]
    apply block
    intro t l b
    have g := a k (by omega) (t-(u+32*k)) (by omega)
    rwa [Nat.add_sub_of_le l] at g

theorem somewhere (w : Nat → Bool) (u m : Nat) (a : w (u+32*m)=(!w u)) :
    ∃k v : Nat,k<m ∧ v<4 ∧ fold (change w) (u+32*k+v)=true := by
  apply Classical.byContradiction
  intro e
  have g := joined w u m (fun k l v b =>
    (show ∀x : Bool,x≠true → x=false by decide) _ (fun z => e ⟨k,v,l,b,z⟩))
  rw [a] at g
  exact (show ∀x : Bool,x≠(!x) by decide) _ g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
