import Rule30.PentaTollSwiftBootSoloRippleMachine

/-! Exact digit counts and queue boundaries for repeated binary
increments. Only the prefix ending at the requested boundary is
needed. Infinite order would give unbounded binary word length. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def digits (w : List Bool) : Nat → List Bool
  | 0 => w
  | n+1 => add true (digits w n)

def time (w : List Bool) : Nat → Nat
  | 0 => 0
  | n+1 => time w n+(digits w n).length

theorem existsDigit {w : List Bool} (e : w≠[]) (n : Nat) : digits w n≠[] := by
  induction n with
  | zero => exact e
  | succ n ih => exact stays _ ih

theorem count (w : List Bool) (n : Nat) : value (digits w n)=value w+n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [digits,correct,ih,Bool.toNat_true,Nat.add_assoc]

theorem unbounded (w : List Bool) (k : Nat) : k<(digits w (2^k)).length := by
  have e := sum (digits w (2^k))
  rw [count] at e
  by_cases a : (digits w (2^k)).length≤k
  · have := Nat.pow_le_pow_right (by decide : 0<2) a
    omega
  omega

variable {x : Row} {w : List Bool}

theorem boundary (h : Active x) (q : x 5=true) (e : w≠[]) (n : Nat)
    (v : Valid x (code w) (time w n)) :
    Active (state x (time w n)) ∧ state x (time w n) 5=true ∧
      pending x (code w) (time w n)=code (digits w n) := by
  induction n with
  | zero => rw [time,first,emptyQ,digits];exact ⟨h,q,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c⟩ := compose x (code w) (time w n) (digits w n).length
    obtain ⟨s,t⟩ := c.mp v
    obtain ⟨u,z,r⟩ := ih s
    rw [r] at t b
    obtain ⟨g,f,m,_⟩ := increment u z (existsDigit e n) t
    rw [time,a,b,m,digits]
    exact ⟨g,f,rfl⟩

theorem storage (h : Active x) (q : x 5=true) (e : w≠[])
    (v : ∀n,Valid x (code w) n) (k : Nat) :
    ∃j,2*k<(pending x (code w) j).length := by
  refine ⟨time w (2^k),?_⟩
  rw [(boundary h q e _ (v _)).2.2,size]
  have := unbounded w k
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
