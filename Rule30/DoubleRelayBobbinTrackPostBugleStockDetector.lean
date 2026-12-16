import Rule30.DoubleRelayBobbinTrackPostBugleStockScript

/-! Exactly the high prefix states, including candidates that
cross the release onto the common background. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (found)
open Flight (marker report)

variable {x : Row} {v b : Bool} {s : List Bool} {c t : Nat}

theorem firstTurn (g : gate x (script c (b::s)) v) (l : c≤100) (dense : Bool)
    (u : t<138628) :
    found true dense x t ↔ v=true ∧ t=53183 := by
  have h := beginBlank (step g) l
  rw [←run_add] at h
  rw [Bugle.read (d:=command b) (y:=script c s) g h dense u]
  cases v <;> simp [admits,command,point]

theorem detected (g : gate x (script c s) v) (l : c≤100) (dense : Bool) (t : Nat) :
    found true dense x t ↔ ∃n<s.length,accum s v n=true ∧ t=138628*n+53183 := by
  induction s generalizing x v t with
  | nil =>
    exact iff_of_false (stop g l _ _) (by simp)
  | cons b s ih =>
    by_cases u : t<138628
    · rw [firstTurn g l _ u]
      constructor
      · rintro ⟨h,rfl⟩
        exact ⟨0,by simp,h,rfl⟩
      rintro ⟨n,_,a,h⟩
      have : n=0 := by omega
      subst n
      exact ⟨a,by omega⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 138628≤t by omega)
    rw [Beacon.shift,ih (step g)]
    constructor
    · rintro ⟨n,p,a,h⟩
      exact ⟨n+1,by simpa using p,a,by omega⟩
    rintro ⟨n,p,a,h⟩
    cases n with
    | zero => omega
    | succ n => exact ⟨n,by simpa using p,a,by omega⟩

theorem raw (g : gate x (script c s) v) (l : c≤100) (dense : Bool) (t : Nat) :
    found true dense x t ↔ ∃n<s.length,run x (138628*n) 164=true ∧ t=138628*n+53183 := by
  rw [detected g l]
  apply exists_congr
  intro n
  apply and_congr_right
  intro u
  rw [site (reached g (Nat.le_of_lt u))]

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
