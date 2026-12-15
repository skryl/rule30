import Rule30.CompassBellCrestTempoFieldCarryHeadsSecond

/-! Each second-generation block begins with two consecutive
actual tape heads. A true selector writes H. A true second head
writes H or HH. The last pair contains the marked probe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity parityAppend)

def hs : Nat → Word
  | 0 => []
  | n+1 => H++hs n

def quantity (a b : Bool) := if b then 2 else a.toNat
def mass : Bool → Word → Nat
  | _,[] => 0
  | a,b::w => quantity a b + mass (a^^b) w

theorem hsAppend (m n : Nat) : hs (m+n)=hs m++hs n := by
  induction m with
  | zero => simp [hs]
  | succ m ih => rw [Nat.succ_add,hs,hs,ih,List.append_assoc]

theorem hsLength (m : Nat) : (hs m).length=32*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hs,List.length_append,ih,show H.length=32 by rfl]
    omega

theorem blockSize (a b : Bool) : (block a b).length=(piece b).length := by
  simp [block,piece]

theorem blocksSize (a : Bool) (w : Word) :
    (blocks a w).length=(w.flatMap piece).length := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    rw [blocks,List.length_append,blockSize,ih,List.flatMap_cons,List.length_append]

theorem thirdOne (a b : Bool) (v : Word) :
    Path (cfg (phase a) (block a b++v)) (piece b).length
      (cfg (phase (a^^b)) (v++hs (quantity a b))) := by
  have h := pass (phase a) (block a b) v (by cases a <;> cases b <;> decide)
  rw [show batch (phase a) (block a b)=hs (quantity a b) by
    cases a <;> cases b <;> decide,blockSize] at h
  cases a <;> cases b <;> exact h

theorem thirdAll (a : Bool) (w v : Word) :
    Path (cfg (phase a) (blocks a w++v)) (w.flatMap piece).length
      (cfg (phase (a^^parity w)) (v++hs (mass a w))) := by
  induction w generalizing a v with
  | nil => simp [blocks,parity,mass,hs,Path,go,iterateSource]
  | cons b w ih =>
    have r := ih (a^^b) (v++hs (quantity a b))
    rw [← List.append_assoc] at r
    have s := (thirdOne a b (blocks (a^^b) w++v)).then r
    simpa only [blocks,List.flatMap_cons,List.length_append,List.append_assoc,parity,mass,
      hsAppend,Bool.xor_assoc] using s

def command (w u : Word) := begin w+(u.flatMap piece).length
def entry (u v : Word) := cfg (phase (parity u))
  (blocks (parity u) v++(trailer (parity (u++v))++hs (mass false u)))

theorem prefixPath (u v : Word) :
    Path (start (u++v)) (command (u++v) u) (entry u v) := by
  have p := written (u++v)
  rw [generated,split,Bool.false_xor,List.append_assoc] at p
  simpa only [entry,List.append_assoc,Bool.false_xor] using
    p.then (thirdAll false u (blocks (parity u) v++trailer (parity (u++v))))

def probe (w : Word) := command w w+4
def terminal (w : Word) := cfg (phase (parity w)+4)
  (true::(z 27++(H++hs (mass false w))))

theorem checkPath (w : Word) : Path (start w) (probe w) (terminal w) := by
  have p := prefixPath w []
  rw [List.append_nil,entry,List.append_nil,blocks,List.nil_append,trailer,
    List.append_assoc] at p
  have h := pass (phase (parity w)) (z 3++[parity w])
    (true::(z 27++(H++hs (mass false w)))) (by cases parity w <;> decide)
  rw [show batch (phase (parity w)) (z 3++[parity w])=[] by cases parity w <;> decide,
    List.append_nil] at h
  exact p.then h

theorem testTerminal (w : Word) : target.marked (terminal w) ↔ parity w=true := by
  unfold terminal
  cases parity w
  · exact iff_of_false (fun h => by have : (12:Nat)=28 := congrArg Fin.val h.1; omega)
      (by decide)
  exact iff_of_true ⟨rfl,rfl⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
