import Rule30.PentaTollEastStrikeGridFifoCadenceBare

/-! Bounding the table, program counter and full tape by a measured
cone. Each encoded instruction increases the saved table numeral.
The reversed marker can therefore be near the start only at bounded
level. The resulting word-length bound is polynomial in the horizon. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
open DoubleRelay.Bobbin
open Track.Latch.Fixed (word)
open Entry (pitch)
open Probe (fixedBoard)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

theorem larger (j r : Nat) : r<Universal.field j r := by
  induction j with
  | zero => rw [Universal.field];omega
  | succ j ih => rw [Universal.field];omega

theorem programSize {n : Nat} (w : List (Two.Instr (Fin n))) :
    w.length≤w.foldr Universal.emit 0 := by
  have q (a b c r : Nat) : r<Universal.line a b c r :=
    Nat.lt_trans (larger c r) (Nat.lt_trans (larger b _) (larger a _))
  induction w with
  | nil => exact Nat.le_refl _
  | cons i w ih =>
    rw [List.length_cons,List.foldr_cons]
    exact Nat.lt_of_le_of_lt ih (by cases i <;> exact q _ _ _ _)

def room (m : Nat) := (2*m^4+2)*pitch+4194304
def power (m : Nat) := room m+12+1+(192*Track.Latch.Fixed.P.length+284)

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem count : n≤Entry.rank p s := by
  have e : n≤Universal.data p := by
    have f := programSize (List.ofFn p)
    rw [List.length_ofFn] at f
    exact f
  unfold Entry.rank
  apply (Nat.le_log2 (show Entry.data p s≠0 by have := Entry.odd p s;omega)).mpr
  unfold Entry.data
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) e)
    (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤7) _)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))))

theorem range (m : Nat) (l : Entry.border p s≤m) :
    2^(Weave.Counter.level (Universal.initial p s)+1)≤2*m^4 := by
  rw [Entry.width] at l
  have h : 2^Entry.rank p s≤m := by omega
  have b : Weave.Counter.level (Universal.initial p s)≤Entry.rank p s*4 := by
    rw [Entry.height];have := count p s;omega
  rw [Nat.pow_succ',Nat.mul_comm 2]
  rw [Nat.mul_comm 2 (m^4)]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.pow_le_pow_right (by decide) b)
    (by rw [Nat.pow_mul];exact Nat.pow_le_pow_left h 4))

theorem size (m : Nat) (l : Entry.border p s≤m) : (word p s).length≤room m := by
  have c : (Track.Latch.Fixed.cells p s).length=2^(Weave.Counter.level (Universal.initial p s)+1) := by
    rw [Track.Latch.Fixed.cells,Weave.Counter.Small.input,List.length_map,Weave.Counter.compact,
      Weave.Counter.length]
    rfl
  rw [word,TrackLyric.Half.full _ _ _ (Startup.localStart p s),
    Startup.exactStride,TrackLyric.Sender.magnitude,c,room,pitch]
  have := range p s m l
  omega

theorem enough (m : Nat) (l : Entry.border p s≤m) :
    (settings (fixedBoard p s)).power≤power m := by
  dsimp only [settings,fixedBoard,Settings.power,power]
  have := (TrackUniform.size (word p s)).2.1
  have := size p s m l
  omega

theorem certified (a b : Nat)
    (ha : guide 2 a=true) (la : recording p s a=false)
    (hb : guide 6 b=true) (lb : recording p s b=false) :
    Entry.border p s≤horizon a+horizon b := by
  rcases Startup.either p s with e|e
  · have v := limit p s a (by rw [e];exact ha) la
    omega
  have v := limit p s b (by rw [e];exact hb) lb
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
