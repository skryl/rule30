import Rule30.DrumEastLampStream

/-! At the input pin three records coexist. The next copy of this
interface receives the last two, followed by the next offered bit.
A separate one-cell assignment can change the third record without
changing the western tape. -/
namespace Rule30.DrumEast.Lamp.Stream
open DrumMirror.Rail (Held)
open Recurrent (frame frame_add frame_zero)
open EdgeTrain (put)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

def span (w : Nat) (d : Bool) := right++(Gate.waitFor w++left d)

def line (s : Nat → Bool) (w : Nat → Nat) (j : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => span (w j) (s j)++line s w (j+1) k

def elapsed (w : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 660+300*w j+elapsed w (j+1) k

/-- After the first three raw bits the payload starts with s j. -/
def Pending (s : Nat → Bool) (w : Nat → Nat) (j : Nat) (x : Row) (a b c : Bool) :=
  ∀ k,Held x (line s w j k) 720 (hand a b c)

def record (a b c : Bool) (s : Nat → Bool) (j : Nat) : Nat → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | k+3 => s (j+k)

theorem cells : ∀a b c,(hand a b c).testBit 94=a ∧
    (hand a b c).testBit 67=b ∧ (hand a b c).testBit 11=c := by decide +kernel

private theorem prefixHeld {x : Row} {qs ys : List Nat} {z n : Nat}
    (h : Held x (qs++ys) n z) : Held x qs n z := by
  refine ⟨?_,h.data⟩
  intro i lo hi
  exact (h.tape i (by rw [List.length_append];omega) hi).trans
    (DrumMirror.Rail.Infinite.fixed qs ys i lo hi)

variable {s : Nat → Bool} {w : Nat → Nat} {j : Nat} {x : Row} {a b c : Bool}

theorem Pending.read (h : Pending s w j x a b c) : x 94=a ∧ x 67=b ∧ x 11=c := by
  have u := (h 0).data
  obtain ⟨d,e,f⟩ := cells a b c
  exact ⟨(u 94 (by decide)).symm.trans d,(u 67 (by decide)).symm.trans e,
    (u 11 (by decide)).symm.trans f⟩

theorem Pending.write (h : Pending s w j x a b c) (v : Bool) :
    Pending s w j (put x 11 v) a b v := by
  intro k
  constructor
  · intro i lo hi
    rw [put,if_neg (by omega)]
    exact (h k).tape i lo hi
  rw [← change a b c v]
  exact DrumMirror.replace (h k).data 11 v

theorem Pending.advance (h : Pending s w j x a b c) :
    Pending s w (j+1) (frame x (660+300*w j)) b c (s j) := by
  intro k
  have t := h (k+1)
  rw [line,span,List.append_assoc,List.append_assoc] at t
  have e := (continueAt (m:=.copy) (f:=false) t (x 11)).2
  rw [Roll.sameWrite,h.read.2.2,output,Bool.xor_false] at e
  have g := (arrived (Gate.retain e)).2.2
  rw [← frame_add,← frame_add,show 330+(300*w j+330)=660+300*w j by omega] at g
  exact g

theorem Pending.all (h : Pending s w j x a b c) (k : Nat) :
    Pending s w (j+k) (frame x (elapsed w j k))
      (record a b c s j k) (record a b c s j (k+1)) (record a b c s j (k+2)) := by
  induction k generalizing j x a b c with
  | zero => rw [elapsed,frame_zero];exact h
  | succ k ih =>
    have e (i : Nat) : record b c (s j) s (j+1) i=record a b c s j (i+1) := by
      match i with
      | 0 | 1 | 2 => rfl
      | i+3 => rw [record,record,show j+1+i=j+(i+1) by omega]
    have g := ih h.advance
    rw [e,e,e,show j+1+k=j+(k+1) by omega] at g
    rw [elapsed,frame_add]
    exact g

theorem Pending.arrival (h : Pending s w j x a b c) (k : Nat) :
    frame x (elapsed w j (k+1)) 11=s (j+k) ∧
    frame x (elapsed w j (k+2)) 67=s (j+k) ∧
    frame x (elapsed w j (k+3)) 94=s (j+k) := by
  exact ⟨(h.all (k+1)).read.2.2,(h.all (k+2)).read.2.1,(h.all (k+3)).read.1⟩

def supply (s : Nat → Bool) (w : Nat → Nat) : Program := fun i => (.supply (s i) false,w i)

private theorem extendsLine (s : Nat → Bool) (w : Nat → Nat) (j k : Nat) :
    right++(Gate.waitFor (w j)++tape (supply s w) (j+1) k)=
      line (fun i => s (i+1)) w j k++(right++Gate.waitFor (w (j+k))) := by
  induction k generalizing j with
  | zero => simp [line,tape]
  | succ k ih =>
    rw [tape,slot,show (supply s w (j+1)).1=.supply (s (j+1)) false by rfl,commands,offer,line,span]
    change right++(Gate.waitFor (w j)++(((left (s (j+1))++right)++Gate.waitFor (w (j+1)))++
      tape (supply s w) (j+1+1) k))=_
    simp only [List.append_assoc]
    rw [ih (j+1),show j+1+k=j+(k+1) by omega]

/-- The triple is reached from the original two-cell initialization.
All later offers are already in the unread western commands. -/
theorem queued (s : Nat → Bool) (w : Nat → Nat) (a b : Bool) (tail : Row) (j : Nat) :
    let p := supply s w
    Pending (fun i => s (i+1)) w j (frame (frame (base p a b tail) (3*phase p j)) 330)
      (state p a b j).1 (state p a b j).2 (s j) := by
  intro p k
  have t := (active p a b tail j).openSlot k
  rw [show (p j).1=.supply (s j) false by rfl,commands,offer,List.append_assoc] at t
  have e := (arrived t).2.2
  change Held _ (right++(Gate.waitFor (w j)++tape (supply s w) (j+1) k)) _ _ at e
  rw [extendsLine] at e
  exact prefixHeld e

theorem physical (s : Nat → Bool) (w : Nat → Nat) (a b : Bool) (tail : Row) (j : Nat) :
    let p := supply s w
    let y := row p a b tail
    let k := phase p j+110
    cell y k 94=(state p a b j).1 ∧ cell y k 67=(state p a b j).2 ∧ cell y k 11=s j := by
  dsimp only
  rw [← grid,← grid,← grid]
  exact (queued s w a b tail j).read

end Rule30.DrumEast.Lamp.Stream
