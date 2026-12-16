import Rule30.TrackChimeFrostFlightGaugeSplitPair

/-! All command marks in the older group are zero on a live arm.
When appending, as many as three more marks can be omitted from
the capture. Only the remaining suffix can require stored levels. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge.Split
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def Quiet (x : Row) (e : Int) (ds : List Nat) (t : Nat) :=
  ∀d,d∈ds → cell x e t d=false

def older (q p : List Nat) := p.drop (p.length-(q.length+3))
def stored (q p : List Nat) := p.take (p.length-(q.length+3))

theorem uniform (w : Word) (r t : Nat) :
    Quiet (Ribbon.row w) (Ribbon.edge w) (taps r) t ↔ 2^r ∣ t := by
  have z : Quiet (Ribbon.row w) (Ribbon.edge w) (taps r) 0 := by
    induction r with
    | zero => simp [Quiet,taps]
    | succ r ih =>
      rw [Quiet,taps,List.forall_mem_cons]
      refine ⟨?_,ih⟩
      have h := tap w r 0
      rw [Nat.mul_zero] at h;exact h
  have y := same w r 0 t
  rw [Nat.zero_add] at y
  rw [←y,Same,Quiet]
  exact forall_congr' fun d => forall_congr' fun h => by rw [z d h]

theorem trim (n m : Nat) :
    (taps n).drop (n-m)=taps (min n m) := by
  induction n with
  | zero => simp [taps]
  | succ n ih =>
    by_cases y : n<m
    · rw [Nat.sub_eq_zero_of_le (by omega),List.drop_zero,Nat.min_eq_left (by omega)]
    rw [show n+1-m=(n-m)+1 by omega,taps,List.drop_succ_cons,ih]
    rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]

variable {w u : Word} {i n : Nat} {b : Bool}

theorem lower (g : Online.At w i (b::u) n) :
    Quiet (Ribbon.row w) (Ribbon.edge w) (taps (3*i+1)) (Arm w i n) := by
  rw [uniform,clock g,Nat.pow_succ]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (by
    rw [Snap.pack];cases b <;> simp [Snap.letter] <;> omega))

theorem omitted (g : Online.At w i (true::u) n) {p : List Nat}
    (z : Recent (Ribbon.row w) (Ribbon.edge w) (Arm w i n) p) :
    Quiet (Ribbon.row w) (Ribbon.edge w) (older (taps (3*i+1)) p) (Arm w i n) := by
  rw [(recent g _).mp z,older,size,size,trim,uniform,clock g,Snap.pack,
    show Snap.letter true=3 by rfl]
  have f : 5+(3+8*Snap.pack u)=8*(1+Snap.pack u) := by omega
  rw [f,←Nat.mul_assoc,show 2^(3*i)*8=2^(3*i+3) from (Nat.pow_add 2 (3*i) 3).symm]
  cases u with
  | nil =>
    refine Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 ?_) _
    simp
  | cons d u =>
    have h : 2 ∣ 1+Snap.pack (d::u) := Nat.dvd_of_mod_eq_zero (by
      rw [Snap.pack];cases d <;> simp [Snap.letter] <;> omega)
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show
      min (3*(i+(d::u).length)+1+1) (3*i+1+3)≤3*i+3+1 by omega)) (by
        rw [Nat.pow_succ];exact Nat.mul_dvd_mul_left _ h)

theorem storage (g : Online.At w i (b::u) n) {p : List Nat}
    (z : Recent (Ribbon.row w) (Ribbon.edge w) (Arm w i n) p) :
    (stored (taps (3*i+1)) p).length=3*u.length-2 := by
  rw [(recent g _).mp z,stored,List.length_take,size,size];omega

end Rule30.TrackChime.Frost.Flight.Gauge.Split
