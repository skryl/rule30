import Rule30.DoubleRelayBobbinTrackQuiet

/-! One physical cell per command, and a total schedule even after halt.
The two increasing counters are external to the Rule 30 orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet
open HiddenTile.Ivy
open Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

structure Hands where
  elapsed : Nat
  extent : Nat

def date (k : Nat) (s : Hands) := s.elapsed+2^k
def site (k : Nat) (s : Hands) := clock.tap (k+1)+(date k s : Int)
def sample (x : Row) (k : Nat) (s : Hands) := run x (date k s) (site k s)

def advance (p : CTS.Program) (k : Nat) (s : Hands) (b : Bool) : Hands :=
  let v := if b then Fifo.table p k else []
  ⟨s.elapsed+skip k b + 2^s.extent*(2*number v),s.extent+v.length⟩

def hands (p : CTS.Program) (m : Nat) (x : Row) : Nat → Hands
  | 0 => ⟨0,m⟩
  | k+1 =>
    let s := hands p m x k
    advance p k s (sample x k s)

def bit (p : CTS.Program) (m : Nat) (x : Row) (k : Nat) :=
  sample x k (hands p m x k)

def synced (w u : Word) (k : Nat) (s : Hands) :=
  age 0 w+s.elapsed=age k u ∧ (u≠[] → s.extent=k+u.length)

theorem later (p : CTS.Program) (m : Nat) (x : Row) (k : Nat) :
    date k (hands p m x k)<date (k+1) (hands p m x (k+1)) := by
  rw [date,date,hands,advance,Nat.pow_succ]
  dsimp only
  have := Nat.two_pow_pos k
  omega

theorem read {k : Nat} {w u : Word} {s : Hands} (h : synced w u k s) :
    sample (board w) k s=u.headD false := by
  have r := reads k u
  rw [←h.1,Nat.add_assoc,clock.add,show clock.P=1 by rfl,Nat.one_mul] at r
  exact r

theorem keep {k : Nat} {w u : Word} {s : Hands} (p : CTS.Program) (h : synced w u k s) :
    synced w (Fifo.takeOne (Fifo.table p k) u) (k+1)
      (advance p k s (sample (board w) k s)) := by
  rw [read h]
  cases u with
  | nil =>
    refine ⟨?_,fun e => (e rfl).elim⟩
    change age 0 w+(s.elapsed+skip k false+2^s.extent*0)=age (k+1) []
    rw [Nat.mul_zero,Nat.add_zero,←Nat.add_assoc,h.1,vacant]
  | cons b u =>
    let v := if b then Fifo.table p k else []
    have a : Fifo.takeOne (Fifo.table p k) (b::u)=u++v := by
      cases b <;> simp [Fifo.takeOne,v]
    have d : s.extent=k+1+u.length := by
      have e := h.2 (by simp)
      rw [List.length_cons] at e
      omega
    rw [a]
    change age 0 w+(s.elapsed+skip k b+2^s.extent*(2*number v))=age (k+1) (u++v) ∧
      (_ → s.extent+v.length=k+1+(u++v).length)
    rw [←Nat.add_assoc,←Nat.add_assoc,h.1,pop,d,write,List.length_append,Nat.add_assoc]
    exact ⟨rfl,fun _ => rfl⟩

theorem aligned (p : CTS.Program) (w : Word) (k : Nat) :
    synced w (line p w k) k (hands p w.length (board w) k) := by
  induction k with
  | zero => exact ⟨rfl,fun _ => (Nat.zero_add _).symm⟩
  | succ k ih => rw [Fifo.tick];exact keep p ih

theorem exact_bits (p : CTS.Program) (w : Word) (k : Nat) :
    bit p w.length (board w) k=(line p w k).headD false := read (aligned p w k)

end Rule30.DoubleRelay.Bobbin.Track.Quiet
