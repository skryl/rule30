import Rule30.TrackChimeFrostFlightParityLatch

/-! A cutoff is fully learned when all smaller ranks have
appeared. Reaching any unlearned rank then gives the same parity. -/
namespace Rule30.TrackChime.Frost.Flight.Parity
open HiddenTile.Ivy.Fifo (Word)
open Online (At gapAt period)
set_option Elab.async false
set_option maxHeartbeats 500000

def parity (j : Nat) := decide (j%2=1)

theorem flip (j : Nat) : parity (j+1)=(!parity j) := by
  apply Bool.eq_iff_iff.mpr
  simp [parity];omega

theorem base (i : Nat) : parity (3*i)=parity i := by
  simp [parity];omega

variable {w : Word} {n r : Nat} {f : Stream}

theorem count (e : 2^r ∣ age w+n) (l : 2^r≤2*n) :
    carry (seed w) n (depth r)=parity r := by
  induction r with
  | zero =>
    rw [span (d:=0) (Nat.zero_le _) ?_,carry];rfl
    intro j _ u z
    obtain ⟨k,rfl⟩ := learned z
    by_cases v : k=0
    · subst k;omega
    have := ordered 0 k (by omega);omega
  | succ r ih =>
    have g := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show r≤r+1 by omega)) e
    rw [Nat.pow_succ] at l
    rw [span (d:=depth r+1) (ordered r (r+1) (by omega)) ?_,
      carry,if_pos (previous e (by omega)),ih g (by omega),flip]
    intro j a b z
    obtain ⟨k,rfl⟩ := learned z
    by_cases v : k=r
    · subst k;omega
    by_cases u : k=r+1
    · subst k;omega
    by_cases h : k<r
    · have := ordered _ _ h;omega
    have := ordered (r+1) k (by omega);omega

theorem atRank (h : Feed w f) {a : Nat} (e : age w+n=2^r*a) (z : a%2=1)
    (l : 2^r≤2*n) : f n=parity r := by
  have b : breaks (seed w) n (depth r) := by
    rw [seed,moveBreak,e,failureAt _ _ _ z]
  rw [read h b,count ⟨a,e⟩ l]

theorem fresh (h : Feed w f) (e : 2^r ∣ age w+n) (l : 2^r≤2*n) (u : n<2^r) :
    f n=parity r := by
  obtain ⟨s,b,v⟩ := h n
  have a := (Online.recorded b _).mp ((through w n r).mpr e)
  rw [v,span a (fun i y _ => clean e u y),count e l]

end Rule30.TrackChime.Frost.Flight.Parity
