import Rule30.DoubleRelayBobbinTrackLatchJitterCarry

/-! Add the finite record to the adjacent-date learner. Each
decision, including the silent refreshes, agrees with the ideal
one-date comparison. No cumulative sum is needed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Carry
open HiddenTile.Ivy.Fifo (Word)
open Interval (oddPart)
open Missing (valuation)
set_option Elab.async false

def decisions (s : Bool) (d : Nat) : Bool × Bool :=
  if s then (Strobe.classify d,Strobe.Guard.refresh d)
  else (((Interval.decode d).map Interval.test).getD false,(Interval.decode d).isSome)

def held (s : Bool) (f : Nat → Nat) :=
  if s then Strobe.Guard.held f else Interval.Cache.held f

def accumulate (s : Bool) (g : Nat → Nat) (i : Nat) (x : Memory) :=
  append (valuation (state s g i)) (valuation (state s g (i+1))) (gap s g i) x

def memory (s : Bool) (g : Nat → Nat) : Nat → Memory
  | 0 => none
  | i+1 =>
    let z := accumulate s g i (memory s g i)
    if (decisions s (odd z)).2 then none else some z

def hits (s : Bool) (g : Nat → Nat) (i : Nat) :=
  (decisions s (odd (accumulate s g i (memory s g i)))).1

variable {s : Bool} {p : CTS.Program} {r f g : Nat → Nat} {e i x d : Nat}

theorem compare (h : oddPart x=oddPart d%2^63) (s : Bool) :
    decisions s x=decisions s d := by
  have a : Interval.residue x=Interval.residue d := by unfold Interval.residue;omega
  have b : Strobe.gain (oddPart x)=Strobe.gain (oddPart d) := by
    unfold Strobe.gain
    rw [show oddPart x%64=oddPart d%64 by omega]
  have c : (Strobe.gain (oddPart x)*oddPart x+4)%2^63=
      (Strobe.gain (oddPart d)*oddPart d+4)%2^63 := by
    rw [b]
    unfold Strobe.gain
    split <;> omega
  have z : Strobe.Guard.extra x=Strobe.Guard.extra d := by
    unfold Strobe.Guard.extra
    dsimp only
    rw [c]
  have y : Strobe.residue x=Strobe.residue d := by unfold Strobe.residue;omega
  simp only [decisions,Strobe.classify,Strobe.Guard.refresh,Strobe.decode,y,z,Interval.decode,a]

theorem growing (h : Valid s p r e f) (u : Accurate s p r e f g) (i : Nat) :
    valuation (state s g i)+3≤valuation (state s g (i+1)) := by
  rw [learned h u]
  cases i with
  | zero =>
    rw [state,pack,Missing.odd _ _ (by omega)]
    have := h.rank
    unfold level
    omega
  | succ i =>
    rw [learned h u]
    have := h.ordered i
    unfold level
    omega

theorem addition (h : Valid s p r e f) (u : Accurate s p r e f g) (i : Nat) :
    ∃t m,valuation (state s g (i+1))≤t ∧ t≤valuation (state s g (i+1))+2 ∧
      f (i+1)=f i+2^t*(2*m+1) := by
  obtain ⟨m,y⟩ := h.signal i
  have b : s.toNat≤shift s (f (i+1)-f i) ∧ shift s (f (i+1)-f i)≤s.toNat+2 := by
    cases s <;> simp [shift] <;> split <;> omega
  rw [learned h u]
  exact ⟨_,m,by omega,by omega,y⟩

theorem saved (s : Bool) (f : Nat → Nat) (i : Nat) :
    held s f (i+1)=if (decisions s (f (i+1)-held s f i)).2 then f (i+1) else held s f i := by
  cases s <;> rfl

def Aligned (s : Bool) (g f : Nat → Nat) (i : Nat) :=
  held s f i≤f i ∧ Holds (valuation (state s g i)) (memory s g i) (f i-held s f i)

theorem current (h : Valid s p r e f) (u : Accurate s p r e f g) (z : Aligned s g f i) :
    held s f i≤f (i+1) ∧
    Holds (valuation (state s g (i+1))) (some (accumulate s g i (memory s g i)))
      (f (i+1)-held s f i) := by
  obtain ⟨t,m,a,b,y⟩ := addition h u i
  obtain ⟨l,w⟩ := z
  have j := extend (d:=f (i+1)-f i) w (growing h u i) ⟨t,m,a,b,by omega⟩
  rw [show f i-held s f i+(f (i+1)-f i)=f (i+1)-held s f i by omega] at j
  rw [accumulate,recovered h u]
  exact ⟨by omega,j⟩

theorem aligned (h : Valid s p r e f) (u : Accurate s p r e f g) (i : Nat) :
    Aligned s g f i := by
  induction i with
  | zero =>
    have y : held s f 0=f 0 := by cases s <;> rfl
    unfold Aligned
    rw [y]
    exact ⟨Nat.le_refl _,Or.inl ⟨rfl,Nat.sub_self _⟩⟩
  | succ i ih =>
    obtain ⟨l,w⟩ := current h u ih
    unfold Aligned
    rw [saved,memory,compare (residue w)]
    split
    · exact ⟨Nat.le_refl _,Or.inl ⟨rfl,Nat.sub_self _⟩⟩
    exact ⟨l,w⟩

theorem equivalent (h : Valid s p r e f) (u : Accurate s p r e f g) (i : Nat) :
    hits s g i=(decisions s (f (i+1)-held s f i)).1 := by
  obtain ⟨_,w⟩ := current h u (aligned h u i)
  rw [hits,compare (residue w)]

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Carry
