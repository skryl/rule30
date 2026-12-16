import Rule30.DoubleRelayBobbinTrackLatchDuoEastWirePhase

/-! Independent choices of distance and phase for every copy.
Positions are ordered even if all earlier receivers wait for the
low pulse and retain the next two ticks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank.Path
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable (P v : Word) (N : Nat → Nat) (D : ∀i, Fin (N i) → Nat)
  (wants : ∀i, Fin (N i) → Int)

def length (i : Nat) := (List.ofFn fun j => width P v i (D i j)+1).foldr max 0

def budget : Nat → Nat
  | 0 => length P v N D 0
  | i+1 => max (budget i) (length P v N D (i+1))

theorem margin (i : Nat) (j : Fin (N i)) :
    width P v i (D i j)+1≤budget P v N D i := by
  have l : length P v N D i≤budget P v N D i := by
    cases i <;> rw [budget] <;> omega
  apply Nat.le_trans _ l
  have m (s : List Nat) {x : Nat} (g : x∈s) : x≤s.foldr max 0 := by
    induction s with
    | nil => contradiction
    | cons y s ih =>
      rw [List.mem_cons] at g
      rw [List.foldr_cons]
      exact g.elim (by intro e;omega) (fun b => Nat.le_trans (ih b) (by omega))
  apply m
  exact List.mem_ofFn.mpr ⟨j,rfl⟩

theorem enough (i : Nat) (j : Fin (N i)) :
    width P v i (D i j)≤budget P v N D i :=
  Nat.le_of_lt (margin P v N D i j)

theorem grows {i l : Nat} (a : i<l) : budget P v N D i≤budget P v N D l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [budget]
    rcases Nat.lt_or_eq_of_le (by omega : i≤l) with e|rfl
    · have := ih e; omega
    omega

def slot (i : Nat) (j : Fin (N i)) :=
  Flex.candidate N i j (aim P v i (D i j) (budget P v N D i) (Flex.beginAt N i j) (wants i j))

def ticket (i : Nat) (j : Fin (N i)) :=
  padded P v i (D i j) (budget P v N D i) (slot P v N D wants i j)

def which (i : Nat) (j : Fin (N i)) :=
  index P v i (D i j) (ticket P v N D wants i j)

theorem positive (i : Nat) (j : Fin (N i)) : 0<ticket P v N D wants i j :=
  Nat.mul_pos (Nat.two_pow_pos _) (Flex.window N i j _).1

theorem span (i : Nat) (j : Fin (N i)) :
    2^budget P v N D i*(143*Flex.capacity N i) ≤ which P v N D wants i j ∧
    which P v N D wants i j < 2^budget P v N D i*(286*Flex.capacity N i) := by
  have u := (Flex.window N i j
    (aim P v i (D i j) (budget P v N D i) (Flex.beginAt N i j) (wants i j))).2
  have y := padded_bound (enough P v N D i j) (slot P v N D wants i j)
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ u.1) y.1,
    Nat.lt_of_lt_of_le y.2 (Nat.mul_le_mul_left _ u.2)⟩

theorem scale {i k : Nat} (e : i<k) (j : Fin (N i)) (m : Fin (N k)) :
    which P v N D wants i j≤2*which P v N D wants k m := by
  have x := (span P v N D wants i j).2
  have y := (span P v N D wants k m).1
  have z := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (grows P v N D e))
    (Nat.mul_le_mul_left 286 (Flex.grows N e))
  have q := Nat.lt_of_lt_of_le x z
  rw [show 286=2*143 from rfl,Nat.mul_assoc 2,Nat.mul_left_comm _ 2] at q
  omega

theorem local_order {i : Nat} {j k : Fin (N i)} (e : j<k) :
    which P v N D wants i j < which P v N D wants i k := by
  have a := (padded_bound (enough P v N D i j) (slot P v N D wants i j)).2
  have b := (padded_bound (enough P v N D i k) (slot P v N D wants i k)).1
  refine Nat.lt_of_lt_of_le a (Nat.le_trans (Nat.mul_le_mul_left _ ?_) b)
  unfold slot Flex.candidate Flex.beginAt
  omega

def beginTime (i : Nat) (j : Fin (N i)) :=
  launch P v i (D i j) (ticket P v N D wants i j)
def done (i : Nat) (j : Fin (N i)) :=
  endAt P v i (D i j) (ticket P v N D wants i j)
def siteAt (i : Nat) (j : Fin (N i)) :=
  post P v i (D i j) (ticket P v N D wants i j)

theorem within {i : Nat} {j k : Fin (N i)} (e : j<k) :
    (done P v N D wants i j:Int)<siteAt P v N D wants i k := by
  have b := radius P v i
  have y := enough P v N D i j
  have z := enough P v N D i k
  have u := distance P v i (D i j)
  have l : slot P v N D wants i j+1≤slot P v N D wants i k := by
    unfold slot Flex.candidate Flex.beginAt
    omega
  have r := Nat.mul_le_mul_left (2^budget P v N D i) l
  rw [Nat.mul_succ] at r
  let B := 2^(budget P v N D i-1)
  have m := margin P v N D i j
  have p := margin P v N D i k
  have eq : 2^budget P v N D i=B*2 := by
    unfold B
    rw [←Nat.pow_succ];congr 1;omega
  have c : wait (width P v i (D i j)) (amount P v i)<B :=
    Nat.lt_of_lt_of_le (bound ..) (Nat.pow_le_pow_right (by decide) (by omega))
  have g : which P v N D wants i j+B≤which P v N D wants i k := by
    unfold which ticket
    rw [padded_index y,padded_index z]
    omega
  have q := Nat.mul_le_mul_left (stepSize P v i) g
  rw [Nat.mul_add] at q
  have o : B ≤ stepSize P v i * B := Nat.le_mul_of_pos_left _ (by omega)
  have w : budget P v N D i - 1 < B := Nat.lt_pow_self (by decide)
  unfold done siteAt endAt post anchor
  rw [spend,spend]
  unfold which at q
  unfold width lag at m p
  unfold lag
  omega

variable {P v} {H : Prop}

theorem distinct (h : Emitter P v H) {i l : Nat} (a : i<l) (j : Fin (N i)) (k : Fin (N l)) :
    (done P v N D wants i j:Int)<siteAt P v N D wants l k :=
  separated h a (positive P v N D wants i j) (positive P v N D wants l k)
    (scale P v N D wants a j k)

theorem selected (t : Tuned P) (h : Emitter P v H) (i : Nat) (j : Fin (N i)) :
    let u := beginTime P v N D wants i j
    let y := siteAt P v N D wants i j
    (38+y+39*↑(u+D i j))%143=(wants i j)%143 ∧
    u%1048576=1 ∧ u%7=tick P v i%7 ∧
    (∀z, z<D i j → run (row P v) (u+z) y=false) ∧
    run (row P v) (u+D i j) y=samples P v true i :=
  ⟨Blank.selected t (enough P v N D i j) _ _, (residues t v i _ _).1,
    (residues t v i _ _).2,arriving h ..⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank.Path
