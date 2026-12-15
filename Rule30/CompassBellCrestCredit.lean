import Rule30.CompassBellCrestBand

/-!
One bounded credit at the location of the moving post. A first
advance with credit zero is the report. Otherwise an advance consumes
one credit. An instruction adds six units per authorized bit. Its
duration and time of arrival are absent from the credit transition.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

def agrees (d : Word) (x : Row) :=
  decide (∀ i : Fin (Port.margin d+1), x (-↑i.val)=master d (-↑i.val))

def live (d : Word) (x : Row) (n : Nat) :=
  agrees d x && decide (∀ j : Fin n, 0<j.val → HeadContact.probe x (origin d) j.val=false)

theorem live_iff (d : Word) (x : Row) (n : Nat) :
    live d x n=true ↔ start d x ∧ HeadContact.Reaches x (origin d) n := by
  rw [live,agrees,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  unfold start origin HeadContact.Reaches
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun i lo hi => ?_,fun j g k => b ⟨j,k⟩ g⟩
    specialize a ⟨(-i).toNat,by omega⟩
    simpa only [show -(↑(-i).toNat:Int)=i by omega] using a
  rintro ⟨a,b⟩
  exact ⟨fun i => a _ (by omega) (by omega),fun j g => b j.val g j.isLt⟩

def contact (d : Word) (x : Row) (f : Nat → Nat) (t : Nat) :=
  live d (frame x t) (f t) && run x (time f t) (site d f t)

theorem contact_iff (d : Word) (x : Row) (f : Nat → Nat) (t : Nat) :
    contact d x f t=true ↔ report d x f t := by
  rw [contact,Bool.and_eq_true,live_iff];rfl

def balance (cap : Nat) (write : Nat → Nat) (pulse : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let v := balance cap write pulse t
    if pulse t then v-1 else min cap (v+6*write t)

def credit (B : Nat) (d : Word) (p : Target) (w : Word) :=
  balance (6*p.width) (wire B d p w) (contact d (board B d w) (place B d w))

def alarm (B : Nat) (d : Word) (p : Target) (w : Word) (t : Nat) :=
  credit B d p w t=0 ∧ struck B d w t

variable {B : Nat} {d w : Word} {p : Target} {t : Nat}

theorem limited : credit B d p w t≤6*p.width := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    unfold credit at *
    rw [balance]
    split
    · omega
    exact Nat.min_le_left _ _

theorem chargeAt (miss : ¬struck B d w t) :
    credit B d p w (t+1)=min (6*p.width) (credit B d p w t+6*wire B d p w t) := by
  unfold credit
  rw [balance,if_neg (fun e => miss ((contact_iff ..).mp e))]

theorem still (miss : ¬struck B d w t) (empty : wire B d p w t=0) :
    credit B d p w (t+1)=credit B d p w t := by
  rw [chargeAt miss,empty,Nat.mul_zero,Nat.add_zero,Nat.min_eq_right limited]

theorem debit (rise : struck B d w t) :
    credit B d p w (t+1)=credit B d p w t-1 := by
  unfold credit
  rw [balance,if_pos ((contact_iff ..).mpr rise)]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
