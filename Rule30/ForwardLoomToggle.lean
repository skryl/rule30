import Rule30.ForwardLoomToggleTable

/-! The return has a second, independently observable property.
Two ten-cell profiles alternate every thirteen sites, for arbitrary
higher continuations. The leading detector cadence is unchanged. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)

def atSite (n : Nat) := site n-1
def mark (n : Nat) := decide (n%2=1)

def Packet (x : Row) (n : Nat) (b : Bool) :=
  Band x (atSite n) 124 10 (profile b 0)

variable {x : Row} {n t k : Nat} {b : Bool}

set_option exponentiation.threshold 2048 in
theorem Packet.read (h : Packet x n b) :
    if b then word x (atSite n) 10=609
    else word x (atSite n) 10=49 ∨ word x (atSite n) 10=817 := by
  have f := h.2
  cases b
  · rw [show profile false 0=2^49 ||| 2^817 by decide +kernel,Nat.testBit_or,
      Nat.testBit_two_pow,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,decide_eq_true_eq] at f
    exact f.imp Eq.symm Eq.symm
  rw [show profile true 0=2^609 by decide +kernel,Nat.testBit_two_pow,decide_eq_true_eq] at f
  exact f.symm

theorem Packet.tag (h : Packet x n b) :
    x (atSite n+4)=(!b) ∧ x (atSite n+2)=false := by
  rw [←show (word x (atSite n) 10).testBit 4=x (atSite n+4) from word_bit _ _ (by decide),
      ←show (word x (atSite n) 10).testBit 2=x (atSite n+2) from word_bit _ _ (by decide)]
  have f := h.read
  cases b
  · rcases (show _ ∨ _ from f) with g|g <;> rw [g] <;> decide
  rw [show word x (atSite n) 10=609 from f]
  decide

theorem Packet.wave (h : Packet x n b) : Wave x (site n) 2 := by
  refine ⟨h.1,?_⟩
  change (flight 2).testBit (word x (atSite n) 5)=true
  rw [←Register.clip _ _ (by decide : 5≤10)]
  have f := h.read
  cases b
  · rcases (show _ ∨ _ from f) with g|g <;> rw [g] <;> decide
  rw [show word x (atSite n) 10=609 from f]
  decide

theorem Packet.report (h : Packet x n b) : first x (16+26*n) := by
  rw [show 16+26*n=flightTime n-2 by dsimp [flightTime];omega]
  exact h.wave.signal (by dsimp [flightTime];omega)

theorem Packet.path (h : Packet x n b) (e : t≤26) :
    Band (run x t) (center (site n) (t+2)) (phase (t+2)) 10 (profile b t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have f := (ih (by omega)).next (valid b (by omega))
    rw [show center (site n) (t+2)-back (decide ((t+2)%2=1))=center (site n) (t+1+2) by
      unfold center back;split <;> simp_all only [decide_eq_true_eq] <;> omega] at f
    apply f.phase
    unfold phase back
    split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem Packet.next (h : Packet x (n+1) b) : Packet (run x 26) n (!b) := by
  have f := (h.path (by decide : 26≤26)).phase (r:=124) (by decide +kernel)
  rw [show center (site (n+1)) (26+2)=atSite n by dsimp [center,atSite,site];omega] at f
  refine ⟨f.1,?_⟩
  have u : ∀ q : Bool, profile q 26 &&& profile (!q) 0=profile q 26 := by decide +kernel
  have g := congrArg (fun y => y.testBit (word (run x 26) (atSite n) 10)) (u b)
  dsimp only at g
  rw [Nat.testBit_and,f.2,Bool.true_and] at g
  exact g

theorem journey (h : Packet x (n+k) (mark (n+k))) :
    Packet (run x (26*k)) n (mark n) := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [show n+(k+1)=n+1+k by omega] at h
    have u := (ih h).next
    rw [show (!mark (n+1))=mark n by
      unfold mark;apply Bool.eq_iff_iff.mpr;simp;omega] at u
    rw [Nat.mul_succ,run_add]
    exact u

end Rule30.ForwardLoom.Toggle
