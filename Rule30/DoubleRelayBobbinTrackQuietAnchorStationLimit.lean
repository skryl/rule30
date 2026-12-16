import Rule30.DoubleRelayBobbinTrackQuietAnchorStationRun

/-! A limitation on sharing appointments. At any positive visit
the capture tick already determines the entire input given its length.
This argument is specific to the chosen exact dyadic calibration. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Station
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Watched (alarm)
open Watched.Control.Motion.Vault (Ray.walk)
open Rotor.Front.Pair.Compass.Queue.Station
set_option Elab.async false

theorem bound (w : Word) : number w<2^w.length := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons b u ih =>
    rw [number,List.length_cons,Nat.pow_succ]
    cases b <;> simp [Bool.toNat] <;> omega

theorem injective {w v : Word} (l : w.length=v.length) (e : number w=number v) :
    w=v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons b w ih =>
    cases v with
    | nil => simp at l
    | cons a v =>
      rw [List.length_cons,List.length_cons] at l
      rw [number,number] at e
      have h : b=a := by cases a <;> cases b <;> simp [Bool.toNat] at * <;> omega
      subst a
      rw [ih (v:=v) (by omega) (by omega)]

theorem reaches (p : CTS.Program) (w : Word) {j : Nat} (h : 0<j) :
    w.length≤horizon p w j := by
  cases j with
  | zero => contradiction
  | succ j =>
    induction j with
    | zero =>
      have v := step p w 1
      rw [(boundary p w 0).2] at v
      change 0+w.length≤arrival p w 2 at v
      rwa [Nat.zero_add] at v
    | succ j ih =>
      exact Nat.le_trans (ih (Nat.succ_pos _)) (Anchor.next p w (j+1))

theorem congruence (p : CTS.Program) (w : Word) {j : Nat} (h : 0<j) (r : Nat) :
    ∃x, number w+(3+atTick p w j r)/2=2^w.length*x := by
  let k := horizon p w j
  have a : 2^(k+1) ∣ age 0 w+atTick p w j r := by
    rw [atTick,←Nat.add_assoc,date]
    change 2^(k+1) ∣ age 0 w+time k (hands p w.length (board w) k) r+2^(k+2)
    rw [address (aligned p w k)]
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.pow_dvd_pow 2 (by omega))
  obtain ⟨x,e⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.add_le_add_right (reaches p w h) 1)) a
  rw [age,Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at e
  exact ⟨x,by omega⟩

theorem unique {p q : CTS.Program} {w v : Word} {j i r s : Nat} (a : 0<j)
    (b : 0<i) (l : w.length=v.length) (e : atTick p w j r=atTick q v i s) : w=v := by
  obtain ⟨x,t⟩ := congruence p w a r
  obtain ⟨y,u⟩ := congruence q v b s
  have f := bound w
  have g := bound v
  rw [e,l] at t
  rw [l] at f
  apply injective l
  rcases Nat.lt_trichotomy x y with k|rfl|k
  · have m := Nat.mul_le_mul_left (2^v.length) (Nat.succ_le_of_lt k)
    rw [Nat.mul_succ] at m
    omega
  · omega
  have m := Nat.mul_le_mul_left (2^v.length) (Nat.succ_le_of_lt k)
  rw [Nat.mul_succ] at m
  omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Station
