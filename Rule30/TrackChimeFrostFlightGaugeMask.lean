import Rule30.TrackChimeFrostFlightRibbonResult

/-! Capture one physical cell per level. Matching these raw bits
recovers an exact recurrence from any origin. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def taps : Nat → List Nat
  | 0 => []
  | k+1 => singleton.distance k :: taps k

theorem size (r : Nat) : (taps r).length=r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [taps,List.length_cons,ih]

def Same (x : Row) (e : Int) (ds : List Nat) (s t : Nat) :=
  ∀d,d∈ds → cell x e t d=cell x e s d

def Return (x : Row) (e : Int) (ds : List Nat) (s t : Nat) :=
  s<t ∧ Same x e ds s t ∧ ∀v,s<v → v<t → ¬Same x e ds s v

inductive Count (x : Row) (e : Int) (ds : List Nat) (s : Nat) : Nat → Nat → Prop
  | zero : Count x e ds s 0 s
  | next {k u t} : Count x e ds s k u → Return x e ds u t → Count x e ds s (k+1) t

theorem sensor (w : Word) (s r : Nat) :
    cell (Ribbon.row w) (Ribbon.edge w) s (singleton.distance r)=singleton.row s (singleton.tap r) := by
  rw [Ribbon.raw _ _ _ (positive r),Clock.row,show singleton.P=1 from rfl,Nat.one_mul]
  rfl

theorem stride (w : Word) (s r k : Nat) :
    cell (Ribbon.row w) (Ribbon.edge w) (s+2^r*k) (singleton.distance r)=
      (cell (Ribbon.row w) (Ribbon.edge w) s (singleton.distance r) ^^ decide (k%2=1)) := by
  rw [sensor,sensor,singleton.stride]

theorem same (w : Word) (r s n : Nat) :
    Same (Ribbon.row w) (Ribbon.edge w) (taps r) s (s+n) ↔ 2^r ∣ n := by
  induction r with
  | zero => simp [Same,taps]
  | succ r ih =>
    rw [taps,Same,List.forall_mem_cons,←Same,ih]
    constructor
    · rintro ⟨a,k,rfl⟩
      have y : k%2≠1 := by
        intro z
        rw [stride,decide_eq_true z,Bool.xor_true] at a
        simp at a
      rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (by omega))
    rintro ⟨k,rfl⟩
    rw [Nat.pow_succ,Nat.mul_assoc,stride,decide_eq_false (by omega),Bool.xor_false]
    exact ⟨rfl,Nat.dvd_mul_right _ _⟩

theorem returns (w : Word) (r s t : Nat) :
    Return (Ribbon.row w) (Ribbon.edge w) (taps r) s t ↔ t=s+2^r := by
  have p := Nat.two_pow_pos r
  constructor
  · rintro ⟨h,g,z⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    have y := Nat.le_of_dvd (show 0<n by omega) ((same ..).mp g)
    by_cases l : 2^r<n
    · exact (z _ (by omega) (by omega) ((same ..).mpr (Nat.dvd_refl _))).elim
    omega
  rintro rfl
  refine ⟨by omega,(same ..).mpr (Nat.dvd_refl _),?_⟩
  intro u a b g
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt a)
  have := Nat.le_of_dvd (show 0<n by omega) ((same ..).mp g)
  omega

end Rule30.TrackChime.Frost.Flight.Gauge
