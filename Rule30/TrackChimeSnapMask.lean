import Rule30.TrackChimeSnapPulse

/-! A pulse going through a live writer clears its single-bit
register on the very next local activation. -/
namespace Rule30.TrackChime.Snap
open HiddenTile.Ivy.Fifo (Word line cursor takeOne)
open Divider (Train Wire)
set_option Elab.async false
set_option maxHeartbeats 300000

def mask (a : Word) (f : Wire) := Divider.choose f (8^a.length) (pack a)

theorem pulse (a : Word) {f : Wire} {n q : Nat} (h : Train f n q) :
    Train (mask a f) (n+pack a*q) (8^a.length*q) := h.filter (within a)

theorem maskLow (a : Word) (f : Wire) (n : Nat) (h : f n=false) : mask a f n=false := by
  simp [mask,Divider.choose,h]

def app (p : CTS.Program) (k : Fin p.size) (b : Option Bool) :=
  if b.getD false then p.rules k else []

variable (p : CTS.Program) (w : Word) (i : Nat)

theorem step (b : Bool) (v : Word) (e : line p w i=b::v) :
    let a := app p (cursor p i) (some b)
    date p w i+pack a*Divider.span p w i+2^rank p w i=date p w (i+1) ∧
    8^a.length*Divider.span p w i=Divider.span p w (i+1) := by
  dsimp only
  rw [date,date,Divider.span,Divider.span,HiddenTile.Ivy.Fifo.tick,e,Drum.scaling,oneStep,
    Drum.size,rank,e,Nat.pow_add,←Sieve.scale]
  cases b <;> exact ⟨rfl,rfl⟩

theorem factorHead (b : Bool) (v : Word) (e : line p w i=b::v) :
    2^rank p w i ∣ Divider.span p w i := by
  rw [rank,Divider.span,e,Nat.pow_add,←Sieve.scale]
  exact reaches _ _ _

theorem factorDate : 2^rank p w i ∣ date p w i := by
  obtain ⟨a,r,v⟩ := factor p w i 0 (fun _ => rfl)
  rw [Nat.zero_mul,Nat.add_zero] at r
  exact ⟨a,r⟩

theorem relay (b : Bool) (v : Word) (e : line p w i=b::v)
    {f : Wire} (h : Good p w i f) :
    Good p w (i+1) (Divider.delay (Sieve.stream p w (seat p w i))
      (mask (app p (cursor p i) (some b)) f) 1) := by
  let a := app p (cursor p i) (some b)
  have g := factorHead p w i b v e
  have s := Divider.slow (Nat.two_pow_pos _) (frequency p w i) (pulse a h)
    (Nat.dvd_add (factorDate p w i) (Nat.dvd_mul_left_of_dvd g _))
    (Nat.dvd_mul_left_of_dvd g _) 1
  have z := step p w i b v e
  rw [Nat.one_mul,z.1,z.2] at s
  exact s

end Rule30.TrackChime.Snap
