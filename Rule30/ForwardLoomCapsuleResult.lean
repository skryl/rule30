import Rule30.ForwardLoomCapsuleChallenge

/-! The fixed oscillator breaks on the first raw write of the
reserved pair, on one growing computation. This is a marked
write experiment with a singleton initial tape. -/
namespace Rule30.ForwardLoom.Capsule
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)
open Watched.Control.Seven.Edge.Sound (alarmBit Failed)
open Watched.Control.Seven.Edge.Sound.Port.Vertical (three two missing quietColumn)

def issued (n : Nat) (v : Bool) :=
  let c := reader n v
  ∃t,c.RawMove (Fast.shape program) (board n v) t ∧
    c.parse (frame (board n v) (2*t)) 3 packet=true

variable (n : Nat) (v : Bool)

theorem issuedAt : issued n v ↔ v=true := by
  constructor
  · rintro ⟨t,a,h⟩
    rw [(command n v t).mp a,successor] at h
    cases v with
    | true => rfl
    | false => have e := h.2;contradiction
  rintro rfl
  exact ⟨duration true,(command n true _).mpr rfl,(successor n true _ _).mpr ⟨rfl,rfl⟩⟩

theorem intrinsic :
    (signalled v ↔ issued n v) ∧
    (issued n v ↔ contact n v 866) ∧
    (alarmBit.eventually (board n v) ↔ issued n v) ∧
    (Failed (board n v) ↔ issued n v) ∧
    ((∃t,three (board n v) t) ↔ issued n v) ∧
    ((∃t,two (board n v) t) ↔ issued n v) := by
  rw [flag,issuedAt,fresh n v (Nat.le_refl 866)]
  refine ⟨Iff.rfl,by simp,?_⟩
  cases v with
  | true =>
    have h := report n
    have q := missing h (by unfold date;omega)
    exact ⟨iff_of_true ⟨_,h.first.1⟩ rfl,iff_of_true h.failed rfl,
      iff_of_true ⟨_,q.1.1⟩ rfl,iff_of_true ⟨_,q.2.1⟩ rfl⟩
  | false =>
    have h := never n
    exact ⟨iff_of_false h.safe.1 (by decide),iff_of_false h.safe.2 (by decide),
      iff_of_false (fun ⟨_,u⟩ => (quietColumn h _).1 u) (by decide),
      iff_of_false (fun ⟨_,u⟩ => (quietColumn h _).2 u) (by decide)⟩

theorem controls {j : Nat} (h : j<64) :
    (marked n (change n j) ↔ j=63) ∧
    (marked n (change n j) ↔ ¬Beacon.Stable (trial n 866 (change n j))) := by
  rw [recognize n h,gate n h]
  simp

end Rule30.ForwardLoom.Capsule
