import Rule30.MarchSpoolRun

namespace Rule30.MovingReel.March.Spool
open Drive (Command Program boot finite)
open Fifo (Gates stream slot first pair front script seed)
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open QueueVeto.FuseLine (First pulse)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Vault (ear report release stored target Route)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {p : Program} {z : Row} {a b s : Bool} {i n k : Nat} {f : Gates}

/-! One fixed temporal word, first occurrence and silence. -/

def Outcome (z : Row) (L : Nat) (v : Bool) :=
  if v then First z 0 (report L) else ∀t,¬pulse z 0 t

def board (f : Gates) (n : Nat) (s a b : Bool) :=
  view (raw f n s a b) (ear (steps n))

theorem result {L : Nat} (h : Route z L a) : Outcome (view z (ear L)) L a := by
  cases a with
  | false => exact fun t p=>h.quiet t ((Vault.listener _).mp p)
  | true =>
    exact ⟨(Vault.listener _).mpr h.ring.1,
      fun t l p=>h.ring.2 t l ((Vault.listener _).mp p)⟩

theorem alarm (f : Gates) (n : Nat) (s a b : Bool) :
    Outcome (board f n s a b) (steps n) (stream f a b n ^^ s) :=
  result (route ..)

theorem iffHigh {L : Nat} (h : Outcome z L a) :
    (∃t,pulse z 0 t) ↔ a=true := by
  cases a with
  | false =>
    simp only [Outcome,Bool.false_eq_true,if_false] at h
    exact ⟨fun ⟨t,p⟩=>False.elim (h t p),fun e=>by contradiction⟩
  | true =>
    simp only [Outcome,if_true] at h
    exact ⟨fun _=>rfl,fun _=>⟨_,h.1⟩⟩

theorem detects (f : Gates) (n : Nat) (s a b : Bool) :
    (∃t,pulse (board f n s a b) 0 t) ↔ stream f a b n≠s := by
  rw [iffHigh (alarm ..)]
  cases stream f a b n <;> cases s <;> decide

theorem reads (f : Gates) (n : Nat) (s a b : Bool) :
    (∃t,pulse (board f n s a b) 0 t) ↔ Fifo.lane (raw f n s a b) (slot n+1)≠s := by
  rw [detects,pin (opened ..)]

end Rule30.MovingReel.March.Spool
