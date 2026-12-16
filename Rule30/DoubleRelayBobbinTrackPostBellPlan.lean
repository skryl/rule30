import Rule30.DoubleRelayBobbinTrackPostBellTone

/-! A universal sequence of deadlines, independent of input
lengths as well as contents. A finite initial segment is unused. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell
open Resume (align)
open Resume.Cost (period duration depth)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def timeCap (i : Nat) := duration i i i+period i i*(2^(3*i+2)*21295)
def bound (i : Nat) := i+timeCap i+64360*(timeCap i+38)+482
def horizon (n i : Nat) := 85180*(bound i+n)+482

def rank : Nat → Nat
  | 0 => align 0 0
  | n+1 => align (n+1) (horizon n (rank n)+1000)

def probe (n m : Nat) := 85180*(bound (rank n)+m)+482
def stop (n : Nat) := probe n n

theorem spacing (n : Nat) : stop n+1000<rank (n+1) := by
  have z := (Resume.aligned (n+1) (stop n+1000)).1
  change _<align (n+1) (stop n+1000);omega

theorem limits (n m : Nat) (h : m≤n) :
    rank n<probe n m ∧ probe n m≤stop n := by
  unfold stop probe bound;omega

theorem grows (n : Nat) : rank n+1000<rank (n+1) := by
  have := limits n n (Nat.le_refl _)
  have := spacing n
  omega

theorem position (n : Nat) : 8*n+20≤rank n ∧ rank n%40=n%40 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := grows n
    refine ⟨?_,(Resume.aligned _ _).2.2⟩
    omega

theorem monotone {p m i : Nat} (a : p≤i) (b : m≤i) :
    period p m≤period i i ∧ duration p m i≤duration i i i := by
  have g : period p m≤period i i := by
    unfold period
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have w : Resume.Cost.width p m i≤Resume.Cost.width i i i := by
    unfold Resume.Cost.width
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
  have d : depth p m i≤depth i i i := by
    have := Nat.mul_le_mul_right (2^(3*i+1)) g
    unfold depth;omega
  unfold duration
  exact ⟨g,Nat.mul_le_mul g (Nat.add_le_add
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d)) _))⟩

def offset (P w : Word) := max P.length w.length

theorem room (P w : Word) (n : Nat) :
    let i := rank (offset P w+n)
    P.length≤i ∧ w.length≤i ∧ (TrackTriplet.init w).length+20≤i := by
  have a := (position (offset P w+n)).1
  dsimp only
  rw [TrackTriplet.init,Weave.length]
  unfold offset at *
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell
