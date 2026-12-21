import Rule30.BobbinLogicTailPrimeEpochForkThird

/-!
A general synchronizing certificate for periodic prefixes. Knowing
one short initial prefix and a high in every intervening column
fixes the entire target prefix at a uniform later time. The suffix
outside the certificate is free throughout.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


open Rule30.Transit.Wake (Closed)
variable {x : Row} {m n w p k : Nat}

def Returns (n w p : Nat) :=
  Covers (motion (exactBand n w) p) n w

theorem Returns.closed (h : Returns n w p) (u : 3∣p)
    (s : Holds x n w) : Closed x p (↑n-1) :=
  (s.later u h).agree s

theorem force (g : Holds x m (w%2^m)) (l : Lit n w m p) (b : Returns n w p)
    (u : 3∣p) (d : 0<m) (r : m≤n) (z : n≤m+k) :
    Holds (ray x (p*k)) n w := by
  let y : Row := fun j => if j<0 then stock j else w.testBit j.toNat
  have f : Holds y n w := by
    refine ⟨fun i a => if_pos (by omega),?_⟩
    exact fun i _ => if_neg (by omega)
  have c := b.closed u f
  have a := advance l f d c (g.agree (f.trim r rfl)) (s:=n-m) (by omega)
  rw [show (↑m:Int)+↑(n-m:Nat)-1=↑n-1 by omega] at a
  have e : Agree (↑n-1) (ray x (p*k)) y := by
    rw [show k=n-m+(k-(n-m)) by omega,Nat.mul_add,Carrier.add]
    exact fun i t => (a.after _ i t).trans (c.multiple _ i t)
  exact ⟨fun i t => (e i (by omega)).trans (f.west _ t),
    fun i t => (e _ (by omega)).trans (f.known i t)⟩

def lock := 12*6063

private theorem lower : ∀c d : Bool,
    Lit (far c) (target c d) 122 12 ∧ Returns (far c) (target c d) 12 ∧
      target c d%2^122=state c d := by
  unfold Lit Returns Covers
  decide +kernel

theorem locked {c d : Bool} (h : Holds x 122 (state c d)) :
    Holds (ray x lock) (far c) (target c d) := by
  obtain ⟨l,b,e⟩ := lower c d
  exact force (by rwa [e]) l b (by decide) (by decide)
    (by cases c <;> decide) (k:=6063) (by cases c <;> decide)
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
