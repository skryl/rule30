import Rule30.DoubleRelayBobbinTrackWitnessDigit

/-! Equality of the final clock forces equality of every generated head and every first stationary reading leading to that clock, even for a competing record with no legality assumptions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Witness
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
open Locator (present rank)
open Locator.Probe (field guess due passes)
set_option Elab.async false

open Retry.Sparse (cursor read tick)

variable {p : CTS.Program} {g i m n : Nat} {C D : Column}
local notation "R" => cursor p g m C
local notation "S" => cursor p g m D

private theorem same_digit {a b : Option Bool} {u v : Nat}
    (e : digit a+8*u=digit b+8*v) : a=b := by
  have d (x : Option Bool) : digit x<8 := by
    cases x with
    | none => decide
    | some x => cases x <;> decide
  have u := d a
  have v := d b
  have y : digit a=digit b := by omega
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> simp [digit] at y ⊢

theorem recover (e : (R n).nominal=(S n).nominal)
    (l : i<n) (z : R i=S i) (h : 3*i+3≤(R i).edge) :
    read p g m C i=read p g m D i := by
  obtain ⟨r,u⟩ := Nat.exists_eq_add_of_le (show i+1≤n by omega)
  obtain ⟨a,b⟩ := remembered h r
  obtain ⟨c,d⟩ := remembered (C:=D) (g:=g) (p:=p) (m:=m) (by rwa [←z]) r
  rw [u,b,d,z] at e
  have y := Nat.eq_of_mul_eq_mul_left
    (show 0<(Queue.panel p).P from (Queue.panel p).e.positive _)
    (Nat.add_left_cancel e)
  exact same_digit (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) y)

theorem history (e : (R n).nominal=(S n).nominal)
    (h : ∀j<n,3*j+3≤(R j).edge) (l : i≤n) : R i=S i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a := ih (by omega)
    have u := recover e (i:=i) (by omega) a (h i (by omega))
    rw [cursor,cursor]
    change Retry.Reader.move _ _ _ _ (read p g m C i)=Retry.Reader.move _ _ _ _
      (read p g m D i)
    rw [a,u]

private theorem raw (p : CTS.Program) (g m : Nat) (C : Column) (i : Nat) :
    decide (read p g m C i=some true)=
      Retry.Sparse.compareAt p g C (3*i+1)
        (Retry.Sparse.phase (3*i) ((cursor p g m C i).nominal/(Queue.panel p).P)) := by
  unfold Retry.Sparse.read Retry.Sparse.atSite Retry.Sparse.inspect
  dsimp only
  split
  · next a => simp [a]
  next a => split <;> simp [a]

theorem aperture (e : (R n).nominal=(S n).nominal)
    (h : ∀j<n,3*j+3≤(R j).edge) (l : i<n) :
    read p g m C i=read p g m D i ∧
    C (tick p g (3*i+1))=D (tick p g (3*i+1)) := by
  have z := history e h (Nat.le_of_lt l)
  have a := recover e l z (h i l)
  have b := raw p g m C i
  rw [a,raw,z,Retry.Sparse.compareAt,Retry.Sparse.compareAt,Bool.xor_left_inj] at b
  exact ⟨a,b.symm⟩

end Rule30.DoubleRelay.Bobbin.Track.Witness
