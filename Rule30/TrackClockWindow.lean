import Rule30.TrackClockLaunch

namespace Rule30.TrackClock

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
set_option Elab.async false

variable {p : CTS.Program} {w P : Word} {k i j t n a b : Nat}

/-- At a pulse, the timing primitive supplies just the elapsed
tick count modulo seven. Twenty bits suffice between pulses. -/
abbrev Store := Fin 20 → Bool
def classify (d : Fin 7) := decide (d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=4)
def initial : Store := fun _=>false

def advance (m : Store) (d : Fin 7) : Store := fun i=>
  if i.val=0 then classify d else m ⟨i.val-1,by omega⟩
def fire (m : Store) (d : Fin 7) := classify d && m 9 && m 19
def timer (f : Nat → Nat) (j : Nat) : Fin 7 :=
  ⟨gap f j%7,Nat.mod_lt _ (by decide)⟩
def history (f : Nat → Nat) : Nat → Store
  | 0 => initial
  | j+1 => advance (history f j) (timer f j)
def notice (f : Nat → Nat) (k : Nat) := fire (history f k) (timer f k)

theorem classified (f : Nat → Nat) (k : Nat) :
    classify (timer f k)=true ↔ accepts (gap f k) := by
  rw [classify,decide_eq_true_eq];rfl

theorem stored (f : Nat → Nat) (k : Nat) (i : Fin 20) :
    history f k i=true ↔ i.val<k ∧ accepts (gap f (k-1-i.val)) := by
  induction k generalizing i with
  | zero => simp [history,initial]
  | succ k ih =>
    rw [history,advance]
    split
    · rename_i h
      rw [classified,h];simp
    rw [ih]
    dsimp only
    rw [show k-1-(i.val-1)=k+1-1-i.val by omega]
    exact and_congr (by omega) Iff.rfl


theorem firing (f : Nat → Nat) (k : Nat) :
    notice f k=true ↔ ∃j,k=j+20 ∧ hit f j := by
  simp only [notice,fire,Bool.and_eq_true,classified,stored]
  change (accepts (gap f k) ∧ (9<k ∧ accepts (gap f (k-1-9)))) ∧
    (19<k ∧ accepts (gap f (k-1-19))) ↔ _
  constructor
  · rintro ⟨⟨a,_,b⟩,l,c⟩
    refine ⟨k-20,by omega,?_⟩
    rw [hit,show k-20+20=k by omega,show k-20+10=k-1-9 by omega,
      show k-20=k-1-19 by omega]
    exact ⟨c,b,a⟩
  rintro ⟨j,rfl,a,b,c⟩
  rw [show j+20-1-9=j+10 by omega,show j+20-1-19=j by omega]
  exact ⟨⟨c,by omega,b⟩,by omega,a⟩

theorem window (f : Nat → Nat) : (∃k,notice f k=true) ↔ reports f := by
  constructor
  · rintro ⟨k,u⟩
    obtain ⟨i,_,h⟩ := (firing f k).mp u
    exact ⟨i,h⟩
  rintro ⟨i,h⟩
  exact ⟨_,(firing f _).mpr ⟨i,rfl,h⟩⟩


end Rule30.TrackClock
