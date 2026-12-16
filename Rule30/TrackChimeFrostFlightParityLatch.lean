import Rule30.TrackChimeFrostFlightOnlineResult

/-! Carry a single bit. Flip it on each passed depth where an
earlier flight ended. Every occupancy latch is initially clear. -/
namespace Rule30.TrackChime.Frost.Flight.Parity
open HiddenTile.Ivy.Fifo (Word)
open Online (At gapAt period)
set_option Elab.async false
set_option maxHeartbeats 500000

def seen (x : Row) (n d : Nat) := ∃m,m<n ∧ breaks x m d

theorem clear (x : Row) (d : Nat) : ¬seen x 0 d := by
  rintro ⟨m,h,_⟩;omega

theorem latch (x : Row) (n d : Nat) :
    seen x (n+1) d ↔ seen x n d ∨ breaks x n d := by
  constructor
  · rintro ⟨m,h,g⟩
    by_cases e : m=n
    · subst m;exact .inr g
    exact .inl ⟨m,by omega,g⟩
  rintro (⟨m,h,g⟩|g)
  · exact ⟨m,by omega,g⟩
  exact ⟨n,by omega,g⟩

open Classical in
noncomputable def carry (x : Row) (n : Nat) : Nat → Bool
  | 0 => false
  | d+1 => if seen x n d then !carry x n d else carry x n d

abbrev Stream := Nat → Bool
def Sent (x : Row) (n : Nat) (v : Bool) :=
  ∃d,breaks x n d ∧ v=carry x n d
def Feed (w : Word) (f : Stream) := ∀n,Sent (seed w) n (f n)

theorem available (w : Word) : ∃f,Feed w f := by
  have z (n : Nat) : ∃v,Sent (seed w) n v := by
    obtain ⟨_,_,_,_,h⟩ := stamp w n
    exact ⟨_,_,(h _).2.mpr rfl,rfl⟩
  exact Classical.axiomOfChoice z

variable {w : Word} {x : Row} {d e n r : Nat} {f : Stream}

theorem read (h : Feed w f) (g : breaks (seed w) n d) :
    f n=carry (seed w) n d := by
  obtain ⟨s,b,v⟩ := h n
  rw [uniqueStop b g] at v;exact v

theorem span (l : d≤e) (y : ∀i,d≤i → i<e → ¬seen x n i) :
    carry x n e=carry x n d := by
  induction e with
  | zero => rw [show d=0 by omega]
  | succ e ih =>
    by_cases g : d=e+1
    · rw [g]
    rw [carry,if_neg (y _ (by omega) (by omega))]
    exact ih (by omega) (fun i a l => y i a (by omega))

theorem learned (g : seen (seed w) n d) : ∃r,d=depth r := by
  obtain ⟨a,_,b⟩ := g
  obtain ⟨r,_,_,_,h⟩ := stamp w a
  exact ⟨r,(h _).2.mp b⟩

theorem previous (e : 2^(r+1) ∣ age w+n) (l : 2^r≤n) :
    seen (seed w) n (depth r) := by
  obtain ⟨k,h⟩ := e
  have v : k≠0 := by
    intro t
    rw [t,Nat.mul_zero] at h
    unfold age at h;omega
  have a := Nat.two_pow_pos r
  refine ⟨n-2^r,by omega,?_⟩
  rw [seed,moveBreak,show age w+(n-2^r)=2^r*(2*k-1) by
    rw [Nat.mul_sub,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_succ,←h];omega,
    failureAt r _ _ (by omega)]

theorem clean (e : 2^r ∣ age w+n) (l : n<2^r) (a : depth r≤d) :
    ¬seen (seed w) n d := by
  rintro ⟨m,u,b⟩
  have g := (through w m r).mp (Online.initialSegment b.1 a)
  have t := Nat.dvd_sub e g
  rw [Nat.add_sub_add_left] at t
  have := Nat.le_of_dvd (show 0<n-m by omega) t
  omega

end Rule30.TrackChime.Frost.Flight.Parity
