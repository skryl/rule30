import Rule30.CouplerStripeSelectBankVoteTrackResult

/-! This is external observation geometry. A single
passive shuttle moves two cells per Rule 30 tick. Its reflection
point moves one site on two fixed phases of a five-tick cycle. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def mirror (t : Nat) : Nat := 2*t/5

def phase (t : Nat) := decide (t%5=2 ∨ t%5=4)

theorem step (t : Nat) : mirror (t+1)=mirror t+(phase t).toNat := by
  unfold phase mirror
  by_cases h : t%5=2 ∨ t%5=4
  · rw [decide_eq_true h,Bool.toNat_true];omega
  rw [decide_eq_false h,Bool.toNat_false]
  obtain a|a|a : t%5=0 ∨ t%5=1 ∨ t%5=3 := by omega
  all_goals omega

def west (s u : Nat) : Int := ↑s-2*↑u
def east (r d : Nat) : Int := ↑(mirror r)+2*↑d

theorem outward (s u : Nat) : west s (u+1)=west s u-2 := by unfold west;omega
theorem inward (r d : Nat) : east r (d+1)=east r d+2 := by unfold east;omega

structure Reflect (s u : Nat) : Prop where
  time : 0<u
  contact : west s u=↑(mirror (s+u))
  before : ∀v : Nat,v<u → ↑(mirror (s+v))<west s v

structure Back (r d : Nat) : Prop where
  time : 0<d
  contact : east r d=↑(r+d:Nat)
  before : ∀v : Nat,v<d → east r v<↑(r+v:Nat)

def RoundTrip (s t : Nat) := ∃u d : Nat,Reflect s u ∧ Back (s+u) d ∧ t=s+u+d

variable {s t : Nat}

theorem cycle (l : 0<s) (f : s%4=0) : RoundTrip s t ↔ t=s+s := by
  constructor
  · rintro ⟨u,d,h,g,e⟩
    have p := h.contact
    have q := g.contact
    unfold west mirror at p
    unfold east mirror at q
    omega
  intro e
  refine ⟨s/4,3*(s/4),⟨by omega,?_,?_⟩,⟨by omega,?_,?_⟩,by omega⟩
  · unfold west mirror;omega
  · intro v a;unfold west mirror;omega
  · unfold east mirror;omega
  intro v a;unfold east mirror;omega

end Rule30.WriteChain.Select.Bank.Vote.Bounce
