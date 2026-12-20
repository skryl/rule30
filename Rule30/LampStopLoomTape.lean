import Rule30.LampStopLoomTrace

/-!
Read six eight-bit slots at fixed checkpoints of each group. Only
vacant slots are discarded. The entire tape is a stream of Rule 30
cells on the same orbit that generates the stationary pulse.
-/
namespace Rule30.LampStop.Loom
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

def frame (x : Row) (m k : Nat) : Word :=
  slot x m (k+1) false ++ slot x m (k+2) true ++
  slot x m (k+3) false ++ slot x m (k+4) true ++
  slot x m (k+5) false ++ slot x m (k+7) false

def cells (x : Row) (m k : Nat) : Nat → Word
  | 0 => []
  | n+1 => frame x m k ++ cells x m (k+8) n

def read (x : Row) (n l : Nat) : CTS.Config (Weave.program table) :=
  let m := width n l
  ⟨Weave.slot (sample x m m),cells x m 0 ((n+1)*l)⟩

def record (c p b : Bool) : Word :=
  if b then (if p then payload else [false])
  else if c && !p then [false] else []

private def output (c p b : Bool) (i : Nat) (a : Bool) : Word :=
  if trit.execute (stateBit p) ((group c b).take i)=2 then Weave.letter a else []

private theorem chart (c p b : Bool) :
    output c p b 1 false ++ output c p b 2 true ++
    output c p b 3 false ++ output c p b 4 true ++
    output c p b 5 false ++ output c p b 7 false=Weave.input (record c p b) := by
  cases c <;> cases p <;> cases b <;> decide +kernel

variable {x : Row} {m k n : Nat} {c p b : Bool} {bs : Word}

theorem Trail.frame (h : Trail x m k (stateBit p) (group c b)) :
    Loom.frame x m k=Weave.input (record c p b) := by
  have room := h.room
  rw [size] at room
  have u (i : Nat) (l : i<8) (a : Bool) : slot x m (k+i) a=output c p b i a := by
    have e := h.read _ _ (List.take_append_drop i _).symm
    rw [List.length_take,size,Nat.min_eq_left (by omega)] at e
    exact e.slot (by omega) a
  rw [Loom.frame,←chart,u 1 (by decide),u 2 (by decide),u 3 (by decide),
    u 4 (by decide),u 5 (by decide),u 7 (by decide)]

theorem manyCells (x : Row) (m k n r : Nat) :
    cells x m k (n+r)=cells x m k n ++ cells x m (k+8*n) r := by
  induction n generalizing k with
  | zero => simp [cells]
  | succ n ih =>
    rw [Nat.succ_add,cells,cells,ih,List.append_assoc,
      show k+8+8*n=k+8*(n+1) by omega]

private theorem more (n : Nat) (p b : Bool) :
    record false p b ++ Depth.writes (n+1) p b=Depth.writes (n+1+1) p b := by
  cases b <;> cases p <;> simp only [record,Depth.writes,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,List.nil_append] <;> try rfl
  rw [Nat.succ_mul (n+1) 2]
  rfl

theorem Trail.copies (h : Trail x m k (stateBit p) (Loom.copies n b)) :
    cells x m k (n+1)=Weave.input (Depth.writes (n+1) p b) := by
  induction n generalizing k with
  | zero =>
    rw [Loom.copies] at h
    rw [cells,h.frame,cells,List.append_nil]
    cases p <;> cases b <;> rfl
  | succ n ih =>
    rw [Loom.copies] at h
    obtain ⟨a,d⟩ := h.split
    rw [size,act] at d
    rw [cells,a.frame,ih d,←more]
    simp only [Weave.input,List.flatMap_append]

theorem Trail.content (h : Trail x m k (stateBit p) (program n bs)) :
    cells x m k ((n+1)*bs.length)=Weave.input (Depth.scan (n+1) p bs).2 := by
  induction bs generalizing k p with
  | nil => simp [cells,Depth.scan,Weave.input]
  | cons b bs ih =>
    rw [program,List.flatMap_cons,←program] at h
    obtain ⟨a,d⟩ := h.split
    rw [block,update] at d
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,manyCells,a.copies,ih d,Depth.scan]
    simp only [Weave.input,List.flatMap_append]

theorem configuration (n : Nat) (bs : Word) :
    read ((layout n).row bs) n bs.length=Weave.start table (Depth.scan (n+1) true bs) := by
  have h := loaded n bs
  have e := h.endState
  rw [length,Nat.zero_add,phase] at e
  rw [read,e.phaseBit,h.content]
  rfl

end Rule30.LampStop.Loom
