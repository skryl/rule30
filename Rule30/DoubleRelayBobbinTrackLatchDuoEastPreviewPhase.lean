import Rule30.DoubleRelayBobbinTrackLatchDuoEastPreview

/-! Freely chosen Flare phases at the 0110 origin itself.
Packets finish before the next selected position is reached.
The shifted origin preserves the residue modulo seven. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Preview
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable (P v : Word)

def phaseAt (i k : Nat) :=
  (38+point P v i k+39*↑(stampAt P v i k))%143

def target (i : Nat) (x : Int) :=
  36*(x+3*flare P v i 0-40*↑(shift P v i))

theorem translated (i k : Nat) (x : Int) :
    phaseAt P v i k=x%143 ↔ flare P v i k=target P v i x%143 := by
  unfold phaseAt point stampAt target flare site date delay
  rw [show 28*stepSize P v i*(4*k)=4*(28*stepSize P v i*k) by ac_rfl]
  simp only [Nat.mul_zero,Nat.add_zero,Int.natCast_add,Int.natCast_mul,
    show ((4:Nat):Int)=4 from rfl,show ((28:Nat):Int)=28 from rfl,Int.mul_assoc]
  omega

theorem short (i : Nat) : shift P v i=0 ∨ shift P v i=7 := by
  unfold shift Pilot.skew
  split <;> first | omega | split <;> omega

theorem gap (i k : Nat) : stampAt P v i k+3 < date P v i (4*k+1) := by
  have := short P v i
  have := radius P v i
  rw [stampAt,date,date,delay,delay,Nat.mul_succ]
  omega

theorem range (i k : Nat) (l : 0<k) :
    0<point P v i k ∧ point P v i k<stampAt P v i k := by
  have := position P v i (show 0<4*k by omega)
  have := behind P v i (4*k)
  unfold point stampAt
  omega

theorem local_order (i : Nat) {k r : Nat} (u : k<r) :
    (stampAt P v i k:Int)+3 < point P v i r := by
  have a := radius P v i
  have b := Nat.mul_le_mul_left (28*stepSize P v i) (by omega : 4*k+4≤4*r)
  rw [Nat.mul_add] at b
  rw [stampAt,point,site,tap,date,date,delay,delay]
  omega

variable (N : Nat → Nat) (wants : ∀i,Fin (N i) → Int)

def retry (i : Nat) (j : Fin (N i)) :=
  Flex.retry P v N (fun l m => target P v l (wants l m)) i j

theorem forward (i : Nat) (j : Fin (N i)) :
    time P v i<stampAt P v i (retry P v N wants i j) := by
  have := (prior P v i (Flex.positive P v N (fun l m => target P v l (wants l m)) i j)).1
  exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)

theorem same (i : Nat) {j m : Fin (N i)} (e : j<m) :
    (stampAt P v i (retry P v N wants i j):Int)+3 < point P v i (retry P v N wants i m) :=
  local_order P v i (Flex.ordered P v N (fun l u => target P v l (wants l u)) i e)

variable {P v} {H : Prop}

theorem different (h : Emitter P v H) {i l : Nat} (b : i<l) (j : Fin (N i)) (m : Fin (N l)) :
    (stampAt P v i (retry P v N wants i j):Int)+3 < point P v l (retry P v N wants l m) := by
  have u : 0<retry P v N wants l m := Flex.positive P v N _ l m
  have y : retry P v N wants i j≤2*retry P v N wants l m := Flex.scale P v N _ b j m
  have d := gap P v i (retry P v N wants i j)
  have r := separated h b
    (show 4*retry P v N wants i j+1+2≤8*(4*retry P v N wants l m) by omega)
  rw [point]; omega

theorem aligned (t : Tuned P) (v : Word) (i : Nat) (j : Fin (N i)) :
    phaseAt P v i (retry P v N wants i j)=(wants i j)%143 :=
  (translated P v i _ _).mpr
    (Flex.phase t v N (fun l m => target P v l (wants l m)) i j)

theorem exact (t : Tuned P) (h : Emitter P v H) (i : Nat) (j : Fin (N i)) :
    let k := retry P v N wants i j
    phaseAt P v i k=(wants i j)%143 ∧ stampAt P v i k%7=tick P v i%7 ∧
    (signal P v i k ↔ samples P v true i=true) :=
  ⟨aligned N wants t v i j,residue ..,all h i _⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Preview
