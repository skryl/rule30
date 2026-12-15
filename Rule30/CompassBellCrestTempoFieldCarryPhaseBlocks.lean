import Rule30.CompassBellCrestTempoFieldCarryPhase

/-! The input words written by phase one and phase two are read
at phases zero and four. A one changes the next phase and emits either
two H blocks or one H block. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

def phase (a : Bool) : Nat := if a then 4 else 0
def parity : Word → Bool
  | [] => false
  | b::w => b^^parity w

def hs : Nat → Word
  | 0 => []
  | n+1 => H++hs n

def quantity (a b : Bool) : Nat := if b then (if a then 1 else 2) else 0
def mass : Bool → Word → Nat
  | _,[] => 0
  | a,b::w => quantity a b + mass (a^^b) w

theorem hsAppend (m n : Nat) : hs (m+n)=hs m++hs n := by
  induction m with
  | zero => simp [hs]
  | succ m ih => rw [Nat.succ_add,hs,hs,ih,List.append_assoc]

theorem hsLength (m : Nat) : (hs m).length=8*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hs,List.length_append,ih,show H.length=8 by rfl]
    omega

theorem chunksAppend (u v : Word) : chunks (u++v)=chunks u++chunks v := by
  induction u <;> simp [chunks, *,List.append_assoc]

theorem parityAppend (u v : Word) : parity (u++v)=(parity u^^parity v) := by
  induction u <;> simp [parity, *,Bool.xor_assoc]

theorem pieceSize (b : Bool) : 4≤(piece b).length ∧ (piece b).length≤8 := by
  cases b <;> decide

theorem block (a b : Bool) (v : Word) :
    Path (cfg (phase a) (piece b++v)) (piece b).length
      (cfg (phase (a^^b)) (v++hs (quantity a b))) := by
  have h := pass (phase a) (piece b) v (by cases a <;> cases b <;> decide)
  rw [show batch (phase a) (piece b)=hs (quantity a b) by
    cases a <;> cases b <;> decide] at h
  cases a <;> cases b <;> exact h

theorem sweep (a : Bool) (w v : Word) :
    Path (cfg (phase a) (chunks w++v)) (chunks w).length
      (cfg (phase (a^^parity w)) (v++hs (mass a w))) := by
  induction w generalizing a v with
  | nil => simp [chunks,parity,mass,hs,Path,go,iterateSource]
  | cons b w ih =>
    have r := ih (a^^b) (v++hs (quantity a b))
    rw [← List.append_assoc] at r
    have s := (block a b (chunks w++v)).then r
    simpa only [chunks,List.length_append,List.append_assoc,parity,mass,hsAppend,
      Bool.xor_assoc] using s

def entry (u v : Word) :=
  cfg (phase (parity u)) (chunks v++(S++H++hs (mass false u)))
def command (w u : Word) := firstPass w+(chunks u).length

theorem prefixPath (u v : Word) :
    Path (start (u++v)) (command (u++v) u) (entry u v) := by
  have p := written (u++v)
  rw [generated,chunksAppend,List.append_assoc] at p
  simpa only [entry,List.append_assoc,Bool.false_xor] using
    p.then (sweep false u (chunks v++(S++H)))

theorem generatedHead (u v : Word) (b : Bool) :
    (entry u (b::v)).phase.val=phase (parity u) ∧
    (entry u (b::v)).tape.head?=some b := by
  unfold entry
  rw [chunks]
  cases parity u <;> cases b <;> exact ⟨rfl,rfl⟩

def probe (w : Word) := command w w+3
def terminal (w : Word) :=
  cfg (phase (parity w)+3) (true::false::false::false::false::(H++hs (mass false w)))

theorem checkPath (w : Word) : Path (start w) (probe w) (terminal w) := by
  have p := prefixPath w []
  rw [List.append_nil] at p
  have h := pass (phase (parity w)) [false,false,false]
    (true::false::false::false::false::(H++hs (mass false w))) (by
    cases parity w <;> decide)
  rw [show batch (phase (parity w)) [false,false,false]=[] by rfl,List.append_nil] at h
  exact p.then h

theorem testTerminal (w : Word) : target.marked (terminal w) ↔ parity w=true := by
  unfold terminal
  cases parity w
  · exact iff_of_false (fun h => by have : (3:Nat)=7 := congrArg Fin.val h.1; omega)
      (by decide)
  · exact iff_of_true ⟨rfl,rfl⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
