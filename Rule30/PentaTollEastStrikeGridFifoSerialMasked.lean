import Rule30.PentaTollEastStrikeGridFifoSerialMask

/-! Conjugate the universal program by a finite-state involution.
Both binary Weave letters now map to alternating stationary domains.
The original 64-cell header and the growth law are unchanged. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 910

theorem skip (u v : Word) (i : Fin 64) (e : u.length=i.val+1) :
    scan (.pre i) (u++v)=u++scan .fresh v := by
  induction u generalizing i with
  | nil => simp at e
  | cons b u ih =>
    rw [List.length_cons] at e
    rw [List.cons_append,cons,advance,send,List.cons_append]
    by_cases a : 0<i.val
    · rw [dif_pos a,ih _ (by change u.length=i.val-1+1;omega)];rfl
    have u0 : u=[] := List.length_eq_zero_iff.mp (by omega)
    rw [dif_neg a,u0];rfl

theorem header (u v : Word) (l : u.length=64) :
    machine.step (u++v)=u++scan .fresh v := skip u v 63 l

theorem lookup (w : Word) (i : Fin 64) (k : Nat) (l : k≤i.val) :
    (scan (.pre i) w)[k]?=w[k]? := by
  induction w generalizing i k with
  | nil => rfl
  | cons b w ih =>
    rw [cons,send,List.cons_append]
    cases k with
    | zero => rfl
    | succ k =>
      rw [advance,dif_pos (by omega),List.getElem?_cons_succ,List.getElem?_cons_succ]
      exact ih _ _ (by change k≤i.val-1;omega)

theorem status (w : Word) : halted (machine.step w) ↔ halted w := by
  change halted (scan (.pre 63) w) ↔ _
  rw [halted,lookup _ _ _ (by decide)];rfl

def compiler := (machine.thenDo Front.table.machine).thenDo machine
def encode (w : Word) := machine.step (Front.table.encode w)

theorem registers : compiler.memory.width≤269 := by
  rw [compiler,Grid.sum,Grid.sum]
  have h : machine.memory.width=65 := rfl
  rw [h]
  have := Front.width
  omega

theorem one (w : Word) :
    compiler.step (machine.step w)=machine.step (Front.table.machine.step w) := by
  rw [compiler,Machine.composed,Machine.composed,undo]

theorem execution (w : Word) (k : Nat) :
    iterateSource compiler.step (encode w) k=
      machine.step (iterateSource Front.table.machine.step (Front.table.encode w) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Tag.add,Tag.add Front.table.machine.step,iterateSource,iterateSource,iterateSource,
      iterateSource,ih,one]

theorem sizeAt (w : Word) (k : Nat) :
    (iterateSource compiler.step (encode w) k).length=66+2*w.length+1572864*k := by
  rw [execution,size,(Front.table.run w k).2]
  rfl

theorem retains (w v : Word) (k : Nat) :
    iterateSource compiler.step (encode w) k=iterateSource compiler.step (encode v) k ↔ w=v := by
  constructor
  · rw [execution,execution]
    intro e
    have d := congrArg machine.step e
    rw [undo,undo] at d
    exact (Front.table.distinguish _ _ _).mp d
  intro e
  rw [e]

theorem universal {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :
    Halts compiler.step halted (encode (Track.Fixed.input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  rw [←Front.universal]
  apply exists_congr
  intro k
  rw [execution,status]

def block (b : Bool) := List.ofFn (fun i : Fin 16 => b ^^ decide (i.val%2=0))
def packed (w : Word) := w.flatMap block

theorem blockSize (b : Bool) : (block b).length=16 := List.length_ofFn

theorem packedSize (w : Word) : (packed w).length=16*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [packed,List.flatMap_cons,List.length_append,blockSize,←packed,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem mapped (b : Bool) (h : Word) :
    scan .fresh (Frame.letters (Weave.letter b) ++ h)=block b++scan .fresh h := by
  have l : machine.sendAll State.fresh (Frame.letters (Weave.letter b))=block b ∧
      machine.endState State.fresh (Frame.letters (Weave.letter b))=State.fresh := by
    cases b <;> exact ⟨rfl,rfl⟩
  rw [scan,Machine.sweepAppend,l.1,l.2]
  rfl

theorem raw (w h : Word) :
    scan .fresh (Frame.letters (Weave.input w)++h)=packed w++scan .fresh h := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Weave.input,List.flatMap_cons,←Weave.input,Frame.add,List.append_assoc,
      mapped,ih,packed,packed,List.flatMap_cons,List.append_assoc]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
