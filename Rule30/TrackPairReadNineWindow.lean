import Rule30.TrackPairReadNineBeatResult

/-! Any report can be recovered after a cold start using at most
floor(3 log₂(t)/8) + 10 bits, including the bit at tick t. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Single (span finish depth Begins)
open TrackFlag.Walk (date edge valid period)
set_option Elab.async false
set_option maxHeartbeats 2300000

def length (t : Nat) := 3*t.log2/8+10

theorem recent {p : CTS.Program} {t : Nat} {w : Word} (a : Begins p) :
    let x := sample p ((Queue.code p).row w)
    Shift.hit table x t=true ↔ heard x (t+1-length t) t := by
  constructor
  · intro h
    rw [same,Reader.atTick,observed] at h
    obtain ⟨l,b⟩ := h
    obtain ⟨e,g,k,s⟩ := exact a b
    obtain ⟨z,u,j,d,q⟩ := b
    have v := room p e
    have m : finish p e=date p e+span p e := rfl
    have n : 6≤span p e := by unfold span;omega
    have o : date p e-2≤u := by
      by_cases r : u<date p e-2
      · have y := spread (n:=span p e) (t:=date p e-2)
          (fun j l => through g (by omega) (by omega)) (fun j l => q _ (by omega) (by omega))
        have f := y (-1) (by unfold Single.ray depth span;omega) (by unfold Single.ray depth;omega)
        rw [Single.one a] at f
        contradiction
      omega
    have i : 2^(16*(e+1))≤t := Nat.le_trans
      (Nat.le_mul_of_pos_left _ (TrackFlag.Glide.pos p)) (by change edge p e≤t;omega)
    have r := Short.ascending i
    rw [Nat.log2_two_pow] at r
    have h : t+1-length t+2≤u := by
      have := Single.small p e
      unfold length
      unfold span at m
      omega
    have y := latePair z j d q h
    rw [Nat.sub_add_cancel l] at y
    rw [heard,observed]
    exact y
  exact fun h => (heardTrue h).2

end Rule30.TrackPairRead.Nine
