import Rule30.QueueDialKiteTrack

/-! The first discrepancy after the leading one is on the unique
moving ray selected by the exact power of two dividing the age. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
open Pulse (Word)
open Ruler (frame)
local notation "line" => Beacon.code.row
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

def depth (i : Nat) := Pin.clock.distance i

theorem whereAt (i : Nat) : Pin.clock.tap i= -↑(depth i) := by
  rw [Fast.Clock.tap,show Pin.clock.d=0 from rfl,Int.zero_sub];rfl

theorem positive (i : Nat) : 0<depth i := by
  have g := (Pin.base i).1
  rw [whereAt] at g;omega

theorem upper (i : Nat) : depth i≤2*2^i :=
  (Odometer.first_spec (Pin.clock.delta i) (Pin.clock.B i)).1

theorem ordered {i j : Nat} (g : i<j) : depth i<depth j := by
  have h := Pin.clock.decreasing g
  rw [whereAt,whereAt] at h;omega

theorem recorded (x : Row) (s m : Nat) :
    found x s m=true ↔ ∃j,j<m ∧ change x s j=true := by
  induction m with
  | zero => simp [found]
  | succ m ih =>
    rw [found,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,l,g⟩|g)
      · exact ⟨j,by omega,g⟩
      exact ⟨m,by omega,g⟩
    rintro ⟨j,l,g⟩
    by_cases e : j=m
    · subst j;exact .inr g
    exact .inl ⟨j,by omega,g⟩

variable (w : Word)

theorem behind (s m : Nat) (h : change (line w) s m=true) : lead w s<m :=
  (passed w s m).mp (Bool.and_eq_true_iff.mp h).1

theorem timing (s i d : Nat) (g : age w s=2^i*(2*d+1)) (r : Nat) :
    Rightmost (frame (frame Pin.single (age w s)) r) (frame Pin.single r) (-↑(depth i)) := by
  have a := Cursor.detect Pin.clock i d 0
  rw [Nat.zero_add,Pin.clock.zero,Fast.Clock.row,show Pin.clock.P=1 from rfl,
    Nat.one_mul,whereAt,←g] at a
  exact Ruler.front a r

theorem emits (s i d : Nat) (g : age w s=2^i*(2*d+1)) (m : Nat) :
    flash (line w) s m=true ↔ m=lead w s+depth i := by
  have h := (changed w s (depth i) (positive i)).mpr (timing w s i d g _).1
  have lower (a : Nat) (e : change (line w) s a=true) : lead w s+depth i≤a := by
    have b := behind w _ _ e
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt b)
    apply Nat.le_of_not_gt
    intro f
    exact ((changed w s z (by omega)).mp e) ((timing w s i d g _).2 _ (by omega))
  rw [flash,Bool.and_eq_true,(show ∀b : Bool,(!b)=true ↔ b≠true by decide),ne_eq,recorded]
  constructor
  · rintro ⟨e,n⟩
    have := lower m e
    exact Nat.le_antisymm (Nat.le_of_not_gt fun y => n ⟨_,y,h⟩) this
  rintro rfl
  exact ⟨h,fun ⟨a,l,e⟩ => Nat.not_le.mpr l (lower _ e)⟩

theorem station (s m : Nat) (g : flash (line w) s m=true) :
    ∃i,m=lead w s+depth i := by
  by_cases h : age w s=0
  · have a := (Bool.and_eq_true_iff.mp g).1
    have l := behind _ _ _ a
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
    have b := (changed w s z (by omega)).mp a
    rw [h,Ruler.origin] at b;contradiction
  obtain ⟨i,d,e⟩ := Ruler.decompose (age w s) (by omega)
  exact ⟨i,(emits w s i d e m).mp g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
