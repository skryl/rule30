import Rule30.TrackLyricWestProbeUniform

/-! A single ordinary countdown selects the equally sized fresh
captures. Start writing at the first remaining delay of the form
three times a power of two. The counter itself supplies this cue. -/
namespace Rule30.TrackLyric.West.Probe.Sync
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Stretch (rawData)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def armed (d : Nat) := d=3*2^(d.log2-1)
instance (d : Nat) : Decidable (armed d) := by unfold armed;infer_instance
def fit (d h : Nat) := 3*2^h<d ∧ d<2*(3*2^h)
def firstDate (p : CTS.Program) (N : Nat) := epoch p N 1+Clock.boot p N
def startDelay (p : CTS.Program) (N : Nat) := firstDate p N-beginTime p N

variable {p : CTS.Program} {w : Word} {j r k t d u : Nat}

theorem trigger (j : Nat) : armed (3*2^j) := by
  have a := Nat.two_pow_pos j
  have q : (3*2^j).log2=j+1 := by
    apply logarithm <;> rw [Nat.pow_succ] <;> omega
  rw [armed,q,Nat.add_sub_cancel]

theorem silence (h : fit d j) : ¬armed d := by
  obtain ⟨l,b⟩ := h
  intro a
  unfold armed at a
  by_cases g : d.log2-1≤j
  · have := Nat.pow_le_pow_right (by decide : 0<2) g
    omega
  have y := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤d.log2-1 by omega)
  rw [Nat.pow_succ] at y
  omega

theorem setup (p : CTS.Program) (N : Nat) :
    64*(period p*8^N)≤epoch p N 1 := by
  have y := jump p N 0
  have b : epoch p N 0=period p*8^N*8 := by
    rw [epoch,block,level,Nat.mul_zero,Nat.add_zero,Nat.pow_succ,Nat.mul_assoc]
  rw [b,Nat.zero_add 1] at y
  omega

theorem boot (o : opening p w 1 t) (e : t=Clock.boot p w.length) :
    beginTime p w.length<date p w 1 t ∧
    fit (startDelay p w.length) (depth p w.length 1) := by
  have g := setup p w.length
  have a := early o Nat.zero_lt_one
  have h := Nat.two_pow_pos (depth p w.length 1)
  rw [span] at g a
  rw [date,startDelay,firstDate,span,←e,fit]
  rw [beginTime,Station.deadline,Nat.mul_assoc 12]
  omega

theorem between (o : opening p w k t) (i : 0<k) (b : opening p w (k+1) u)
    (e : date p w k t+d=date p w (k+1) u) :
    fit d (depth p w.length (k+1)) := by
  have g := jump p w.length k
  have a := early o i
  have h := early b (Nat.succ_pos _)
  have z := Nat.two_pow_pos (depth p w.length (k+1))
  rw [span _ _ (k+1)] at g h
  rw [date,date,span _ _ (k+1)] at e
  unfold fit
  omega

abbrev State := Option (Nat × List Pair)
def store (n : Nat) (z : Pair) (v : List Pair) :=
  if v=[] ∧ ¬armed n then [] else v++[z]
def update (p : CTS.Program) (z : Pair) : State → State
  | none => none
  | some (0,v) => (reply p v).map fun n => (n-1,[])
  | some (d+1,v) => some (d,store (d+1) z v)
def live (p : CTS.Program) (f : Nat → Pair) (b q : Nat) : Nat → State
  | 0 => some (q,[])
  | j+1 => update p (f (b+j+1)) (live p f b q j)
def pulse (p : CTS.Program) (f : Nat → Pair) (b q j : Nat) :=
  live p f b q j≠none ∧ live p f b q (j+1)=none

variable {x : State} {z : Pair}

theorem localStop (p : CTS.Program) (z : Pair) (x : State) :
    (x≠none ∧ update p z x=none) ↔ ∃v,x=some (0,v) ∧ positiveBit (Stretch.high v)=true := by
  rcases x with _|⟨_|d,v⟩
  · simp
  · simp [update,reply]
  simp [update]

end Rule30.TrackLyric.West.Probe.Sync
