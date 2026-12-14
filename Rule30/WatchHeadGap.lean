import Rule30.WatchHeadExpose

/-!
A row begins with a pulse, an arbitrarily long interval of zeros
and two unguarded operands. The pulse reaches their OR on the
opposite causal boundary. The resulting NOR has an arbitrary
programmable continuation.
-/
namespace Rule30.Watched.Control.Motion.Head.Gap

open FeedRail Vault
open Vault.Ray (wire walk readout)
open Fifteen.Relay.Cycle (Same)

def pair (a : Bool) (x : Nat) := prepend 1 a.toNat x
def zeros (n x : Nat) := prepend (2*n) 0 x
def together (n : Nat) (a : Bool) (x : Nat) := zeros n (pair a x)
def controller (n : Nat) (a : Bool) (p : Rail) :=
  FeedRail.insert 1 a.toNat (FeedRail.insert (2*n) 0 (wire 0 n (shove p true)))

def update (n : Nat) (a : Bool) (x : Nat) :=
  tick true (walk (together n a x) n)

theorem left {p q : Rail} {l : Nat} (e : Same p q l) (k z : Nat) :
    Same (FeedRail.insert k z p) (FeedRail.insert k z q) (k+l) := by
  intro i hi
  rw [FeedRail.insert,FeedRail.insert]
  split
  · rfl
  exact e _ (by omega)

theorem extend {p q : Rail} {l : Nat} (e : Same p q l) (n : Nat) (a : Bool) :
    Same (controller n a p) (controller n a q) (n+1+l) := by
  have k := left (left (wire_same (e.push true) 0 n) (2*n) 0) 1 a.toNat
  exact fun i h => k _ (by omega)

theorem pair_bits (a : Bool) (x : Nat) :
    (pair a x).testBit 0=a ∧ (pair a x).testBit 1=x.testBit 0 := by
  have h := congrArg (fun z => z.testBit 0) (trim 1 a.toNat x)
  dsimp only at h
  rw [Nat.testBit_shiftRight] at h
  refine ⟨(bottom _ _ _ 0 Nat.zero_lt_one).trans ?_,h⟩
  cases a <;> rfl

theorem zero (n x : Nat) : zeros n x%2^(2*n)=0 := by
  simp [zeros,prepend]

private theorem known (x n j : Nat) :
    (walk (zeros n x) 0).testBit (j+2*n)=x.testBit j := by
  have h := congrArg (fun z => z.testBit j) (trim (2*n) 0 x)
  dsimp only at h
  rw [Nat.testBit_shiftRight,Nat.add_comm (2*n)] at h
  exact h

theorem bottom_bit (x n t : Nat) (e : t≤n) :
    (walk (zeros n x) t).testBit (2*(n-t))=x.testBit 0 := by
  induction t with
  | zero =>
    simpa only [Nat.zero_add,Nat.sub_zero] using known x n 0
  | succ t ih =>
    rw [walk,Ray.hop_bit,Ray.zeros (zero n x) t _ (by omega),
      Ray.zeros (zero n x) t _ (by omega),show 2*(n-(t+1))+2=2*(n-t) by omega,
      ih (by omega)]
    simp [localRule]

theorem or_bits (x n t : Nat) (e : t≤n) :
    ((walk (zeros n x) t).testBit (2*(n-t)) ||
     (walk (zeros n x) t).testBit (2*(n-t)+1))=(x.testBit 0 || x.testBit 1) := by
  induction t with
  | zero =>
    rw [bottom_bit _ _ _ e,Nat.sub_zero,Nat.add_comm (2*n),known]
  | succ t ih =>
    rw [bottom_bit _ _ _ e,walk,Ray.hop_bit,Ray.zeros (zero n x) t _ (by omega),
        show 2*(n-(t+1))+1+1=2*(n-t) by omega,
        show 2*(n-(t+1))+1+2=2*(n-t)+1 by omega,localRule,ih (by omega)]
    cases x.testBit 0 <;> simp

theorem nor (n : Nat) (a : Bool) (x : Nat) :
    (update n a x).testBit 0=(!(a || x.testBit 0)) := by
  have v := or_bits (pair a x) n n (Nat.le_refl _)
  rw [Nat.sub_self,Nat.mul_zero,Nat.zero_add,(pair_bits a x).1,(pair_bits a x).2] at v
  rw [update,tick_zero,localRule,together,v,Bool.true_xor]

theorem prepare (p : Rail) (n : Nat) (a : Bool) (x : Nat) :
    shift (1+2*n) (build (controller n a p) x)=
    build (wire 0 n (shove p true)) (together n a x) := by
  rw [controller,shifts,FeedRail.place _ (bottom _ _ _ ) (trim _ _ _)]
  exact FeedRail.place _ (bottom _ _ _) (trim _ _ _)

theorem arrive (p : Rail) (n : Nat) (a : Bool) (x : Nat) :
    frame (build (controller n a p) x) n (n+1)=
      build (shove p true) (walk (together n a x) n) := by
  have v := Ray.across (together n a x) n (shove p true)
  have e : ∀ u<n,readout (together n a x) u=readout 0 u := Ray.unused (zero n (pair a x))
  rw [Ray.common e,←prepare] at v
  funext i
  have h := congrFun v i
  rw [Diagonal.Packets.Ground.right,moved,shift,
    show i+↑n-↑(1+2*n:Nat)=i-↑(n+1:Nat) by omega] at h
  exact h

theorem done (p : Rail) (n : Nat) (a : Bool) (x : Nat) :
    frame (build (controller n a p) x) (n+1) (n+1)=build p (update n a x) := by
  have h : frame (build (controller n a p) x) (n+1) (n+1)=
      run (frame (build (controller n a p) x) n (n+1)) 1 := by
    rw [frame,frame,run_add,moved]
  rw [h,arrive]
  exact one _ _ _ (by intro;contradiction)

def head (n : Nat) (a : Bool) : Block where
  steps := n+1
  span := n+1
  route := controller n a
  update := update n a
  good _ := True
  pace := Nat.le_refl _
  extend h := extend h _ _
  done _ p := done p _ _ _

end Rule30.Watched.Control.Motion.Head.Gap
