import Rule30.DoubleRelayBobbinTrackRetryWallTurn

/-! An observable effect of the data-dependent choice. The verdicts
at the same date are opposite. At the earlier of the two next holds
the observers occupy adjacent sites. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (p : CTS.Program)

theorem report_at (Y : World) (k : Nat) :
    report p (stream p Y) (second p (visit p Y k)) ↔ result p Y k=some none := by
  have m {a b : Nat} (l : a<b) :
      second p (visit p Y a)<second p (visit p Y b) := by
    obtain ⟨_,_,x⟩ := between p Y a
    obtain ⟨y,z,_⟩ := between p Y b
    by_cases e : a+1=b
    · rw [e] at x;omega
    have := increasing p Y (show a+1<b by omega)
    omega
  rw [playback]
  constructor
  · rintro ⟨i,h,r⟩
    rcases Nat.lt_trichotomy i k with u|rfl|u
    · have := m u;omega
    · exact r
    have := m u;omega
  exact fun h => ⟨k,rfl,h⟩

theorem sooner {Y Z : World} {k : Nat} (u : hold p Z k=hold p Y k)
    (e : hold p Z (k+1)<hold p Y (k+1)) :
    site p Z (hold p Z (k+1))+1=site p Y (hold p Z (k+1)) := by
  have b := rises p Z k
  have a : hold p Z (k+1)<hold p Z (k+1+1) := increasing p Z (by omega)
  rw [site,site,interval_index p Z (Nat.le_refl _) a,interval_index p Y (by omega) e]
  omega

variable (w : Word) (n : Nat)
local notation "X" => Encoding.row (Queue.code p) w
local notation "Y" => changed p w n Channel.late
local notation "K" => Queue.Diagonal.date p (3*n+2)
local notation "U" => visit p (run X) K

theorem identical {t : Nat} (l : t<hold p (run X) K) :
    site p Y t=site p (run X) t ∧ stream p Y t=stream p (run X) t := by
  obtain ⟨a,b⟩ := bounded p (run X) t
  let j := lag p (run X) t
  have r : j<K := by
    by_cases e : j=K
    · unfold j at e;rw [e] at a;omega
    by_cases s : K<j
    · have := increasing p (run X) s;unfold j at *;omega
    omega
  have g (i : Nat) (d : i≤K) : hold p Y i=hold p (run X) i := by
    rw [hold,hold,untouched p w n .late d]
  have q := interval_index p Y (k:=j) (t:=t)
    (by rw [g _ (Nat.le_of_lt r)];exact a) (by rw [g _ r];exact b)
  rw [stream,stream,site,site,q]
  exact ⟨rfl,ahead p w n .late r t⟩

theorem toggle (l : w.length<n) (a : (tape p w n).head?≠some true) :
    let t := second p U
    report p (stream p Y) t ↔ ¬report p (stream p (run X)) t := by
  have u : visit p Y K=U := untouched p w n .late (Nat.le_refl _)
  have h : result p (run X) K=some (tape p w n).head? :=
    (delivered p w _ _).mpr ⟨n,rfl,rfl⟩
  have y := report_at p Y K
  rw [u,low p w n l] at y
  dsimp only
  rw [y,report_at,h]
  cases b : (tape p w n).head? with
  | none => decide
  | some x =>
    cases x
    · decide
    contradiction

theorem diverged (l : w.length<n) (a : (tape p w n).head?≠some true) :
    let t := min (hold p Y (K+1)) (hold p (run X) (K+1))
    second p U<t ∧
      (site p Y t+1=site p (run X) t ∨ site p (run X) t+1=site p Y t) := by
  have u : visit p Y K=U := untouched p w n .late (Nat.le_refl _)
  have z : hold p Y K=hold p (run X) K := by rw [hold,hold,u]
  have h := (between p Y K).2.2
  rw [u] at h
  have g := (between p (run X) K).2.2
  have e := rescheduled p w n l a
  dsimp only
  refine ⟨by omega,?_⟩
  by_cases b : hold p Y (K+1)<hold p (run X) (K+1)
  · rw [Nat.min_eq_left (Nat.le_of_lt b)]
    exact Or.inl (sooner p z b)
  rw [Nat.min_eq_right (by omega)]
  exact Or.inr (sooner p z.symm (by omega))

end Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
