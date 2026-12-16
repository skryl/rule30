import Rule30.DoubleRelayBobbinTrackRetryLag

/-! A chronological two-pass moving reader. Its first pass learns only
the length. No first-pass payload is retained. Each command then uses
two samples, a header lookup and arithmetic on the running addresses.
There is no search for the end during the execution pass. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

structure Plans where
  boot : Plan
  work : Plan

variable (s : Plans) (size d : Nat) (x : Row)
local notation "B" => Queue.board d x

def measure := count s.boot B x

def offset (m : Nat) := resume B (cutoff s.boot B x m)

def sampleAt (m n t : Nat) :=
  read B x (3*n) t (delay s.work (offset s d x m) n) (s.work.lost n)

def cursor (m : Nat) : Nat → Cursor
  | 0 => ⟨0,3*m⟩
  | n+1 =>
    let c := cursor m n
    move B (Queue.read size d x) (3*n) c (sampleAt s d x m n c.nominal)

def answer (m n : Nat) := sampleAt s d x m n (cursor s size d x m n).nominal

/-- Outer none means the length scan needs another iteration.
Some none is a genuine physical empty reading. -/
def query (budget n : Nat) := (measure s d x budget).map fun m => answer s size d x m n

def windowStart (m n : Nat) := start B (3*n)
  (cursor s size d x m n).nominal (delay s.work (offset s d x m) n)

def windowEnd (m n : Nat) := finish B (3*n)
  (cursor s size d x m n).nominal (delay s.work (offset s d x m) n)

theorem transition (m : Nat) :
    cutoff s.boot B x m+(B).P*8*s.work.missed 0 < windowStart s size d x m 0 :=
  resumed ..

theorem ordered_windows (m n : Nat) :
    windowEnd s size d x m n+(B).P*(2^(3*(n+1)+3)*s.work.missed (n+1)) <
      windowStart s size d x m (n+1) := by
  apply ordered
  rw [cursor]
  exact nondecreasing ..

theorem retained (m n : Nat) (a : Channel → Bool)
    (h : ∀c,c≠s.work.lost n → a c=value B x (3*n)
      (cursor s size d x m n).nominal (delay s.work (offset s d x m) n) c) :
    recover (s.work.lost n) (reference B (3*n)) a=answer s size d x m n :=
  omitted B x _ _ _ _ a h

theorem time_band (m n : Nat) (c : Channel) :
    let t := tick B (3*n) (cursor s size d x m n).nominal
      (delay s.work (offset s d x m) n) c
    windowStart s size d x m n≤t ∧ t≤windowEnd s size d x m n := bounds ..

variable (p : CTS.Program) (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => List.length (Queue.data p)
local notation "Q" => Queue.panel p

theorem measured (n : Nat) :
    measure s D X n=if w.length≤n then some w.length else none := by
  rw [measure,(Queue.fixedClock (Queue.ready p w)).1,Queue.encoded,Queue.install]
  exact counted ..

theorem header_read :
    Queue.read p.size D X=register p := by
  funext j
  rw [Queue.encoded,Queue.read,Queue.install,Queue.Panel.deck,Queue.panel,Queue.retained,Queue.retrieved]
  rfl

theorem sampled (m n : Nat) :
    sampleAt s D X m n (elapsed p w n)=(tape p w n).head? := by
  rw [sampleAt,samples,(Queue.fixedClock (Queue.ready p w)).1,arrival,Queue.install,received]

theorem cursor_at (n : Nat) :
    cursor s p.size D X w.length n=
      ⟨elapsed p w n,Queue.limit (3*n) (tape p w n)⟩ := by
  induction n with
  | zero =>
    rw [cursor,elapsed,Queue.limit,Nat.mul_zero,Nat.zero_add]
    rfl
  | succ n ih =>
    rw [cursor,ih]
    dsimp only
    rw [sampled,header_read,(Queue.fixedClock (Queue.ready p w)).1,moved,
      elapsed,Nat.mul_succ 3 n,tape_next]

theorem decoded (n : Nat) :
    answer s p.size D X w.length n=(tape p w n).head? := by
  rw [answer,cursor_at]
  exact sampled ..

theorem total (budget n : Nat) :
    query s p.size D X budget n=
      if w.length≤budget then some (tape p w n).head? else none := by
  rw [query,measured]
  split
  · exact congrArg some (decoded s p w n)
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
