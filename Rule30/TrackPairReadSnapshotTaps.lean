import Rule30.TrackPairReadSnapshotResult
import Rule30.TrackPairReadNineWindow

/-! A sparse one-row read. A zero at each designated tap is
equivalent to a whole blank interval, on all strobe phases. -/
namespace Rule30.TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open Pulse (Word)
open TrackFlag.Walk (date valid wins plan)
set_option Elab.async false
set_option maxHeartbeats 1800000

def taps (q : Panel) (x : Row) (n : Nat) :=
  ∀j,j<n → x (q.tap j)=false

theorem low (q : Panel) (s n : Nat) :
    taps q (q.stream s) n ↔ 2^n ∣ s := by
  constructor
  · intro h
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨k,rfl⟩ := ih (fun j l => h j (by omega))
      have r := h n (by omega)
      rw [q.active,decide_eq_false_iff_not] at r
      rw [Nat.pow_succ]
      exact ⟨k/2,by rw [Nat.mul_assoc,show 2*(k/2)=k by omega]⟩
  intro h j l
  have b : 2^(j+1) ∣ s := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) h
  obtain ⟨k,rfl⟩ := b
  rw [Nat.pow_succ,Nat.mul_assoc,q.active,decide_eq_false (by omega)]

theorem sparse {p : CTS.Program} {w : Word} {e : Nat} (a : valid p e) :
    taps (panel p) (Ruler.frame ((Queue.code p).row w) (date p e)) (3*(plan p e).length+3)
      ↔ wins p w e := by
  rw [TrackFlag.Walk.snapshot,low]
  refine ⟨TrackFlag.Walk.exact a,?_⟩
  intro h
  rw [TrackFlag.Walk.winning a h]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (TrackFlag.Walk.enough a)) _

end Rule30.TrackPairRead.Snapshot
