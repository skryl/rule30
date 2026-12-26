import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkTriple
import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkShortRun

/-! Transporting the actual 29 cell strip until the final packet. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 5400000

def At (r : Row) (t n z j : Nat) :=
  ∀i : Nat,i<29 → bit 256 z i j=Rule30.run r (8*t) (-↑t-9*↑n-29+↑i)
def Stock (r : Row) (N : Nat) :=
  ∀t n : Nat,t+n=N → ∀i : Nat,i<9*n → Rule30.run r (8*t) (-↑t-1-↑i)=stock i

variable {r : Row} {N : Nat} {x t n j : Nat}

theorem keep (x : Nat) {i j : Nat} (a : i<29) (b : j<256) :
    bit 256 (clip x) i j=bit 256 x i j := by
  rw [clip,bit,Nat.testBit_and,ones_bit,decide_eq_true (by omega),Bool.and_true]
  rfl

theorem moving {y : Row} {o : Int} {a j : Nat}
    (h : ∀i : Nat,i<45 → bit 256 a i j=y (o+↑i)) (t i : Nat) (l : i+2*t<45) :
    bit 256 (Short.rolled a t) i j=Rule30.run y t (o+↑i+↑t) := by
  induction t generalizing i with
  | zero =>
    rw [Short.rolled,Rule30.run,show o+↑i+↑(0:Nat)=o+↑i by omega]
    exact h _ (by omega)
  | succ t ih =>
    rw [Short.rolled,update_bit,Rule30.run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show o+↑i+↑(t+1:Nat)-1=o+↑i+↑t by omega,
      show o+↑(i+1:Nat)+↑t=o+↑i+↑(t+1:Nat) by omega,
      show o+↑(i+2:Nat)+↑t=o+↑i+↑(t+1:Nat)+1 by omega]

theorem step (s : Stock r N) (a : At r t (n+1) x j) (b : j<256)
    (l : 1≤n) (p : t+(n+1)=N) :
    At r (t+1) n (turn ((n+1)%67) x) j := by
  let o : Int := -↑t-9*↑(n+1:Nat)-29
  let q := (n+1)%67
  have h (i : Nat) (li : i<45) :
      bit 256 (join 256 29 x (Short.tail q 16)) i j=Rule30.run r (8*t) (o+↑i) := by
    by_cases e : i<29
    · rw [join_left b e]
      exact a i e
    rw [join_right (by omega),Short.phaseBits _ _ _ _ b (by omega),
      show o+↑i= -↑t-1-↑(9*(n+1)+28-i:Nat) by unfold o;omega,
      s t _ p _ (by omega),stock,stock]
    congr 1
    unfold q
    omega
  intro i hi
  have f := moving h 8 i (by omega)
  rw [←Rule30.run_add,←Nat.mul_succ,
    show o+↑i+↑(8:Nat)= -↑(t+1:Nat)-9*↑n-29+↑i by unfold o;omega] at f
  rw [turn,keep _ hi b]
  exact f

theorem sweep (s : Stock r N) (a : At r t n x j)
    (b : j<256) (p : n%67=65) (q : t+n=N) (k : Nat) (h : k≤67) (kn : k<n) :
    At r (t+k) (n-k) (wind x k) j := by
  induction k with
  | zero => exact a
  | succ k ih =>
    have f := ih (by omega) (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at f
    have e := step s f b (by omega) (by omega)
    rw [show (n-(k+1)+1)%67=(132-k)%67 by omega] at e
    exact e

theorem laps (k : Nat) (s : Stock r N) (a : At r t (n+67*k) x j)
    (b : j<256) (l : 1≤n) (p : n%67=65) (q : t+(n+67*k)=N) :
    At r (t+67*k) n (rounds x k) j := by
  induction k generalizing x t with
  | zero => simpa [rounds] using a
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at a
    have e := sweep s a b (by omega) (by omega) 67 (by decide) (by omega)
    rw [Nat.add_sub_cancel] at e
    have g := ih e (by omega)
    rw [rounds,show t+67*(k+1)=t+67+67*k by omega]
    cases r : wind x 67 <;> rw [r] at g <;> exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
