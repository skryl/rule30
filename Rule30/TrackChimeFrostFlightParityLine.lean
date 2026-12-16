import Rule30.TrackChimeFrostFlightParityHead

/-! Center the singleton on the receiver. Pair tests, latch
updates and straight westward delivery use unit speeds in the lab. -/
namespace Rule30.TrackChime.Frost.Flight.Parity
open HiddenTile.Ivy.Fifo (Word)
open Online (At gapAt period)
set_option Elab.async false
set_option maxHeartbeats 500000

def source (w : Word) : Row := fun i => seed w (i+15-↑(age w))
def westSite (w : Word) (n k : Nat) := (age w:Int)+↑n-↑k
def dueAt (w : Word) (n i : Nat) := age w+2*n+i
def hop (d : Nat) := d/2+1
def siteAt (w : Word) (n d : Nat) := westSite w n (hop d)+if d%2=0 then 1 else 0
def sample (w : Word) (n d : Nat) := run (source w) (n+hop d) (siteAt w n d)
def endAt (w : Word) (n d : Nat) :=
  (∀s,s<d → sample w n s=true) ∧ sample w n d=false

theorem shift (w : Word) (t : Nat) (i : Int) :
    run (source w) t i=run (seed w) t (i+15-↑(age w)) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1+15-↑(age w)=i+15-↑(age w)-1 by omega,
      show i+1+15-↑(age w)=i+15-↑(age w)+1 by omega]

theorem test (w : Word) (n d : Nat) : sample w n d=here (seed w) n d := by
  unfold sample siteAt westSite hop here right left west
  rw [shift]
  split <;> congr 1 <;> omega

theorem prefixPass (w : Word) (n d : Nat) :
    (∀s,s<d → sample w n s=true) ↔ flightTo (seed w) n d := by
  induction d with
  | zero => simp [flightTo,travels];intros;omega
  | succ d ih =>
    rw [sweep,←ih,←test]
    constructor
    · intro h;exact ⟨fun s l => h s (by omega),h d (by omega)⟩
    rintro ⟨h,u⟩ s l
    by_cases e : s=d
    · rw [e];exact u
    exact h s (by omega)

theorem stop (w : Word) (n d : Nat) : endAt w n d ↔ breaks (seed w) n d := by
  rw [endAt,prefixPass,test];rfl

theorem tracks (w : Word) (n k d : Nat) :
    westSite w n (k+1)=westSite w n k-1 ∧ siteAt w (n+1) d=siteAt w n d+1 := by
  unfold siteAt westSite
  omega

theorem receipt (w : Word) (n d : Nat) (e : endAt w n d) :
    0≤westSite w n (hop d) ∧ n+hop d+(westSite w n (hop d)).toNat=dueAt w n 0 := by
  have := Online.arrival w n d ((stop ..).mp e)
  unfold westSite hop dueAt
  omega

open Classical in
noncomputable def bit (w : Word) (n : Nat) : Nat → Bool
  | 0 => false
  | d+1 => if ∃m,m<n ∧ endAt w m d then !bit w n d else bit w n d

theorem parityLaw (w : Word) (n d : Nat) : bit w n d=carry (seed w) n d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : (∃m,m<n ∧ endAt w m d) ↔ seen (seed w) n d := by
      simp only [seen,stop]
    rw [bit,carry,ih]
    by_cases h : seen (seed w) n d
    · rw [if_pos h,if_pos (e.mpr h)]
    rw [if_neg h,if_neg (mt e.mp h)]

def Message (w : Word) (n T : Nat) (a : Bool) :=
  ∃d,endAt w n d ∧ T=n+hop d+(westSite w n (hop d)).toNat ∧ a=bit w n d

theorem delivery (w : Word) (n T : Nat) (a : Bool) :
    Message w n T a ↔ T=dueAt w n 0 ∧ Sent (seed w) n a := by
  constructor
  · rintro ⟨d,h,rfl,rfl⟩
    exact ⟨(receipt _ _ _ h).2,d,(stop ..).mp h,parityLaw ..⟩
  rintro ⟨rfl,d,h,rfl⟩
  have a := (stop ..).mpr h
  exact ⟨d,a,(receipt _ _ _ a).2.symm,(parityLaw ..).symm⟩

end Rule30.TrackChime.Frost.Flight.Parity
