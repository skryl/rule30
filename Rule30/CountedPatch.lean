import Rule30.CountedArrival

/-!
Wrap a finite program and the loaded counter between two fixed periodic
tails. The entire controller depends on the arrival time alone.
-/
namespace Rule30.Counted
open Packet Watched.Control.Twelve TritLatch

structure Layout where
  turns : Nat
  long : Bool
  payload : Nat
  cmd : Commands

namespace Layout

def flight (p : Layout) := time p.turns p.long
def duration (p : Layout) := p.flight+216*p.cmd.length
def head (p : Layout) := origin p.cmd.length-p.flight
def start (p : Layout) : Int := 1-p.duration-extent p.duration
def raw (p : Layout) := row p.head p.turns p.long p.payload (future p.cmd)
def tail (p : Layout) := pack (blocks p.turns p.long) p.payload

def bits (p : Layout) : List Bool :=
  let d := p.duration
  let n := extent d
  List.ofFn fun i : Fin (n+326*p.cmd.length+89+(p.tail.log2+1)) =>
    if i.val < n then back 0 d (n-1-i.val) else p.raw (p.start+i.val)

theorem aligned (p : Layout) : p.head+time p.turns p.long=origin p.cmd.length := by
  rw [head,flight,Int.sub_add_cancel]

theorem span (p : Layout) : p.head = 1-p.duration+326*(p.cmd.length:Int) := by
  rw [head,origin,duration]
  omega

theorem waiting (p : Layout) :
    Staged p.raw p.head p.turns p.long p.payload (future p.cmd) := staged _ _ _ _ _

end Layout

abbrev Compiler := List Bool → Layout

def code (load : Compiler) : Encoding where
  left := Latched.encode.left
  right := ⟨[false],by decide⟩
  start w := (load w).start
  data w := (load w).bits

variable (load : Compiler) (w : List Bool)

theorem controller : Controller ((code load).row w) (load w).duration 0 := by
  intro n
  simp only [Encoding.row,code]
  split
  · rename_i h
    rw [Latched.left_at,←outside (load w).duration 0]
    congr 1
    unfold Layout.start at *
    omega
  rename_i h
  unfold Layout.start at h
  simp only [Layout.bits,List.length_ofFn]
  rw [dif_pos (by unfold Layout.start;omega)]
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  rw [if_pos (by unfold Layout.start;omega)]
  congr 1
  unfold Layout.start
  omega

theorem packet_side : Same ((code load).row w) (load w).raw (load w).duration := by
  intro i hi
  simp only [Encoding.row,code]
  rw [if_neg (by unfold Layout.start;omega)]
  simp only [Layout.bits,List.length_ofFn]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [if_neg (by unfold Layout.start;omega)]
    congr 1
    unfold Layout.start
    omega
  rename_i h
  unfold Layout.start at h
  have a := (load w).span
  have bound : (load w).head+89+↑((load w).tail.log2+1:Nat)≤i := by omega
  rw [Layout.raw,row,if_neg (by omega),if_neg (by omega),
    ←Layout.tail,Watched.short (load w).tail _ (by omega)]
  simp [Period.read]

theorem live (far : 221≤(load w).head) {q : Bool} {s : Fin 3}
    (odd : (load w).payload.testBit 0=true)
    (ready : trit.Ready (run (load w).raw (load w).flight)
      ((load w).head+(load w).flight) s (future (load w).cmd))
    (accept : trit.execute s (load w).cmd=stateBit q) (t : Nat) :
    let stop := (load w).duration+21
    pulse.fires (run ((code load).row w) t) ↔ stop≤t ∧ (t-stop)%17=0 ∧ q=true :=
  observed (load w).waiting odd far (load w).aligned ready
    (controller load w) (packet_side load w) ((trit.advance_execute _ _ _).trans accept) t

end Rule30.Counted
