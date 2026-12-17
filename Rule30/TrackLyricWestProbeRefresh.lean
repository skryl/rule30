import Rule30.TrackLyricWestProbeRecent

/-! A nonempty production on the ordinary eight-phase table lasts
longer than the entire next read window. All raw samples used after
that production can be acquired after the current launch. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table appendants lengths)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1400

variable {p : CTS.Program} {w v u : Word} {k n t : Nat} {a : Bool}

theorem room (p : CTS.Program) (n : Nat) {u : Word} (r : 3≤u.length) :
    radius p (n+u.length) < period p*(8^n*Queue.body u) := by
  have g := bodyFloor u
  have l : 512≤8^u.length := Nat.pow_le_pow_right (by decide : 0<8) r
  have a : 9*8^u.length<16*Queue.body u := by omega
  have d := Nat.mul_lt_mul_of_pos_left a
    (Nat.mul_pos (nonzero p) (Nat.pow_pos (n:=n) (by decide : 0<8)))
  rw [radius,units,Nat.pow_add]
  rw [show 9*unit p*(8^n*8^u.length)=unit p*8^n*(9*8^u.length) by ac_rfl,
    show 16*unit p*(8^n*Queue.body u)=unit p*8^n*(16*Queue.body u) by ac_rfl]
  exact d

theorem shapes (P : Word) (k : Nat) (a : Bool) :
    Queue.production (table P) (3*k) a=[] ∨ 3≤(Queue.production (table P) (3*k) a).length := by
  cases a with
  | false => exact .inl rfl
  | true =>
    let v := Queue.production (table P) (3*k) true
    have h : v∈appendants P := by
      rw [appendants]
      exact List.mem_ofFn.mpr ⟨Queue.phase (table P) (3*k),rfl⟩
    have e := List.mem_map_of_mem (f:=List.length) h
    rw [lengths] at e
    simp only [List.mem_cons,List.not_mem_nil] at e
    change v=[] ∨ 3≤v.length
    rw [←List.length_eq_zero_iff]
    rcases e with e|e|e|e|e|e|e|e|e <;> first | exact .inl e | exact False.elim e | exact .inr (by rw [e];omega)

theorem advanceTail (e : line p w k=a::v) : Empty.tailAt p w (k+1)=
    Empty.tailAt p w k+(Queue.production p (3*k) a).length := by
  rw [Empty.tailAt,Empty.tailAt,Station.command e,e,List.length_append,List.length_cons]
  omega

theorem reset (e : line p w k=a::v) (g : 3≤(Queue.production p (3*k) a).length) :
    radius p (Empty.tailAt p w (k+1))<period p*Queue.cost p (3*k) a v := by
  rw [advanceTail e]
  apply Nat.lt_of_lt_of_le (room p _ g)
  rw [Queue.cost,Queue.limit,Empty.tailAt,e,
    show 3*k+3+3*v.length=3*(k+(a::v).length) by simp;omega,Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)

theorem refresh (P : Word) (e : line (table P) w k=a::v)
    (l : Empty.writing (table P) w k) :
    radius (table P) (Empty.tailAt (table P) w (k+1))<
      period (table P)*Queue.cost (table P) (3*k) a v := by
  rcases shapes P k a with h|h
  · unfold Empty.writing at l
    rw [advanceTail e,h,List.length_nil,Nat.add_zero] at l
    exact False.elim (Nat.lt_irrefl _ l)
  exact reset e h

theorem advances (P : Word) (e : line (table P) w k=a::v) :
    let p := table P
    radius p (Empty.tailAt p w (k+1))<
      radius p (Empty.tailAt p w k)+period p*Queue.cost p (3*k) a v := by
  by_cases h : Empty.writing (table P) w k
  · exact Nat.lt_of_lt_of_le (refresh P e h) (Nat.le_add_left ..)
  have l : Empty.tailAt (table P) w (k+1)=Empty.tailAt (table P) w k :=
    Nat.le_antisymm (Nat.le_of_not_gt h) (lengthNext ..)
  dsimp only
  rw [l]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (positive _) (Queue.crossed ..).1)

end Rule30.TrackLyric.West.Probe
