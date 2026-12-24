import Rule30.BobbinRelayRailTwinStageTurnGatedParityHead

/-!
Bit-parallel witnesses for the actual edge and its visible prefix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Bound (x : Tape) (n : Nat) (p : Bool) (s : Strip) :=
  tail (drop x n) 130 p ∧ Range.Inside x (n-2) 128 s ∧ 2≤n

def Frame (x : Tape) (n : Nat) (p : Bool) (y : Row) (l : Int) :=
  l%2=↑p.toNat ∧ ∀i : Nat,y (l-↑i)=x (n+i)

def clear (x : Tape) (n : Nat) (p : Bool) :=
  ∀ {y l},Frame x n p y l → ¬Alert y

def high (w j : Nat) := (w%2^130) >>> j

/-- All bits from q-k+1 west are forced. Above q they match the stripe. -/
def solid (p : Bool) (s : Strip) (q k : Nat) :=
  decide (2≤k ∧ k≤q+1 ∧ q<130 ∧ q%2≠p.toNat) &&
  high s.1 (q+1)==high (checker p) (q+1) &&
  high (s.1 ^^^ s.2) (q+1-k)==high (2^130-1) (q+1-k) &&
  (s.1.testBit q || !(s.1.testBit (q-1)))

variable {x : Tape} {n q i k : Nat} {p : Bool} {s : Strip}
  {y : Row} {l : Int}

theorem sameBit {u v j : Nat} (h : high u j=high v j) (d : j≤i) (r : i<130) :
    u.testBit i=v.testBit i := by
  have a := congrArg (fun z : Nat => z.testBit (i-j)) h
  simp only [high,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,
    show j+(i-j)=i by omega,show i-j+j=i by omega,decide_eq_true r,Bool.true_and] at a
  exact a

theorem located (h : Bound x n p s) (w : Frame x n p y l) (d : solid p s q k=true) :
    Edge y (l-↑q) ∧ ∀i : Nat,i<k → y (l-↑q+↑i)=s.1.testBit (q-i) := by
  simp only [solid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at d
  obtain ⟨⟨⟨⟨a,b,c,e⟩,stripe'⟩,forced⟩,lead⟩ := d
  have row (i : Nat) (lo : q+1-k≤i) (hi : i<130) :
      y (l-↑i)=s.1.testBit i := by
    have t := sameBit forced lo hi
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hi] at t
    have g := h.2.1 i hi
    rw [Nat.sub_add_cancel h.2.2,Range.readCell,Growth.fits] at g
    rw [w.2]
    cases v : s.1.testBit i <;> cases u : s.2.testBit i <;> cases f : x (n+i) <;>
      simp [v,u,f] at t g ⊢
  have par := w.1
  refine ⟨⟨by omega,?_,?_⟩,?_⟩
  · intro z j
    let i := (l-z).toNat
    have r : q<i := by unfold i;omega
    rw [show z=l-↑i by unfold i;omega]
    suffices u : y (l-↑i)=stripe p i by
      rw [u,stripe]
      apply decide_eq_decide.mpr
      cases p <;> simp at par ⊢ <;> omega
    by_cases m : i<130
    · rw [row _ (by omega) m,sameBit stripe' (by omega) m,tone p i m]
    rw [w.2]
    exact h.1 i (by omega)
  · rw [row q (by omega) c,show l-↑q+1=l-↑(q-1 : Nat) by omega,row _ (by omega) (by omega)]
    cases v : s.1.testBit q <;> cases u : s.1.testBit (q-1) <;> simp [v,u] at lead ⊢
  intro i f
  rw [show l-↑q+↑i=l-↑(q-i : Nat) by omega,row _ (by omega) (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
