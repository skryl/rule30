import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinWrite

/-! Every higher permanent register admits a literal command.
The parity of the address determines which adjacent input
pair to use. The arrival time is the geometric distance to
the target guard divided by two. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)

def lane (n : Nat) := decide (slot n%2=0)

def time (n : Nat) := (slot n-upper (lane n))/2

def config (m : Nat) (w : Word) (n : Nat) (a b v : Bool) :=
  trial (loaded m w) (slot n) (lane n) a b v

theorem timing (n : Nat) : distance (lane n) (slot n) (time n) := by
  have h := far n
  unfold distance time lane upper
  simp only [decide_eq_true_eq]
  split <;> omega

theorem late (n : Nat) : 85525<time n := by
  have a := far n
  have h := bounds (lane n)
  have b := timing n
  unfold distance at b
  omega

theorem spaced {i j : Nat} (h : i<j) : slot i+1<slot j := by
  have a := ordered h
  apply Nat.lt_of_not_ge
  intro g
  have v := silent (j+1) (fun _ => true) j (by omega) 0
  have m := literal (j+1) (fun _ => true) i (by omega)
  rw [show (↑(slot j)-1:Int)=↑(slot i) by omega] at v
  simp [ray,Rule30.run,m] at v

theorem earlier {i j : Nat} (h : i<j) : time i<time j := by
  have f := spaced h
  have u := timing i
  have v := timing j
  have a := bounds (lane i)
  have b := bounds (lane j)
  unfold distance at u v
  omega

theorem distant (n : Nat) : (58287:Int)<slot n := by have := far n;omega

variable {m n : Nat} (w : Word) (a b v : Bool)

theorem literals (m n : Nat) :
    let x := config m w n a b v
    let o := lane n
    x (upper o)=(a ^^ o) ∧ x (↑(upper o)-1)=(b ^^ o) ∧ x (slot n)=v :=
  ⟨(pins _ _ _ _).1,(pins _ _ _ _).2,literalTarget (distant n) _ _ _ _⟩

theorem only (m n : Nat) (i : Int) (l : i≠upper (lane n))
    (r : i≠↑(upper (lane n))-1) (g : i≠slot n) :
    config m w n a b v i=loaded m w i :=
  fixed (installed m w) (distant n) _ _ _ _ i g l r

theorem stored (m n i : Nat) (l : i<m) (r : i≠n) :
    config m w n a b v (slot i)=w i := by
  have f := bounds (lane n)
  have g := far i
  have z : slot i≠slot n := by
    rcases Nat.lt_or_gt_of_ne r with h|h
    · exact Nat.ne_of_lt (ordered h)
    exact Ne.symm (Nat.ne_of_lt (ordered h))
  rw [only _ _ _ _ _ _ _ (by omega) (by omega) (by omega),literal m w i l]

theorem program (l : n<m) (f : Bool → Bool) :
    ∃a b : Bool,∀v : Bool,ray (config m w n a b v) (time n+1) (slot n)=f v :=
  arbitrary (installed m w) (distant n) (silent m w n l) (timing n) f

theorem read (l : n<m) (t : Nat) (r : t≤time n) :
    ray (config m w n a b v) t (slot n)=(phase (loaded m w) (slot n) t ^^ v) :=
  old (installed m w) (distant n) (silent m w n l) (timing n) a b v t r

theorem gate (m n : Nat) : ray (config m w n a b v) 3 58287=(a && b) :=
  computed _ _ _ _

theorem transfer (l : n<m) :
    let x := config m w n true b v
    ray x (time n+1) (slot n)=
      ((!bias (loaded m w) (slot n) (lane n) (time n) true) ^^ ray x 3 58287) :=
  overwrite (installed m w) (distant n) (silent m w n l) (timing n) b v

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
