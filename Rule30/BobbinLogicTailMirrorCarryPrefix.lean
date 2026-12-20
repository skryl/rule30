import Rule30.BobbinLogicTailMirrorCarryBoard

/-! The same program has an actual, visible updated register after
every prefix. Changing the register at a boundary would feed that new
value to exactly the remaining commands. The main theorem uses no
changes anywhere in the trajectory. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry
open Drift (Sends flat)
open Action (below)
set_option Elab.async false

theorem append (n : Nat) (w : Tape) (u v : List Op) :
    pack n w (u++v)=pack (n+elapsed u) (pack n w u) v := by
  induction u generalizing n w with
  | nil => rfl
  | cons o u ih =>
    rw [List.cons_append,pack,ih,elapsed,Nat.add_assoc,pack]

theorem unchanged {i n : Nat} (h : i≤n) (o : Op) :
    Sends (flat i) (west n o) (flat i) (below (west n o) (flat i)) ∧
    Sends (flat i) (east n o) (flat i) (below (east n o) (flat i)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have a := entry (i+k) o
  have b := leave (i+k) o
  rw [Nat.add_assoc,Drift.flat.add i k,Drift.flat.add i (k+ticks o),List.append_assoc] at a
  rw [Nat.add_assoc,Drift.flat.add i k,Drift.flat.add i (k+ticks o),List.append_assoc] at b
  exact ⟨Latch.Counter.initial a rfl,Latch.Counter.initial b rfl⟩

def pending (i n : Nat) (w : Tape) : List Op → Tape
  | [] => w
  | o::t => pending i (n+ticks o)
      (below (west n o) (flat i)++w++below (east n o) (flat i)) t

theorem wrapped {i n : Nat} {w w' : Tape} (h : i≤n)
    (hw : Sends (flat i) w (flat i) w') (t : List Op) :
    Sends (flat i) (pack n w t) (flat i) (pending i n w' t) := by
  induction t generalizing n w w' with
  | nil => exact hw
  | cons o t ih =>
    obtain ⟨a,b⟩ := unchanged h o
    rw [pack,pending]
    exact ih (by omega) ((a.join hw).join b)

def stage (i : Nat) (r : Bank) (t : List Op) := pending i i r.data t

theorem split (r : Bank) (u v : List Op) :
    turns ⟨4,board r (u++v)⟩ (elapsed u)=⟨4,stage (elapsed u) (execute r u) v⟩ := by
  have a := wrapped (Nat.le_refl _) (complete r u) v
  rw [board,append,Nat.zero_add,←board,Spool.held a.1]
  exact congrArg (State.mk 4) a.2

theorem remaining (i : Nat) (r : Bank) (v : List Op) :
    turns ⟨4,stage i r v⟩ (elapsed v)=⟨4,(execute r v).data⟩ := by
  have p := Drift.deposit_ok i r.data
  have a := wrapped (Nat.le_refl _) p v
  have b := assemble p v
  have f : turns ⟨4,pack i (Drift.deposit i r.data) v⟩ i=⟨4,stage i r v⟩ := by
    rw [Spool.held a.1]
    exact congrArg (State.mk 4) a.2
  rw [←f,←turns.add,Spool.held b.1]
  exact congrArg (State.mk 4) b.2

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry
