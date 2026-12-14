import Rule30.RunwayAlarm
import Rule30.ClockReceiver
import Rule30.BranchLoop

/-!
A continuously watched stationary detector for arbitrary finite chains
of conditional polynomial tests. The common receiver uses only the total
duration of the chain and the requested accepting bit. Every intermediate
register remains readable at its physical clock boundary.
-/
namespace Rule30.BranchAlarm
open BranchRail BranchLoop Runway
open ClockLatch (Tailed)
open TritLatch (pulse origin extent)

def count (u : List Stage) (a : Bool) := distance (elapsed u) a
def head (u : List Stage) (a : Bool) := origin (count u a)-movement u

def code (u : List Stage) (a : Bool) :=
  (build u).run (belt (count u a))

def seed (u : List Stage) (a b : Bool) : Row := fun i =>
  let j := head u a
  if i<j then code u a (j-1-i).toNat
  else if i<j+16 then (Packet.trit.state (flag b)).testBit (i-j).toNat else false

theorem prepared (u : List Stage) (a b : Bool) :
    Live (seed u a b) (head u a) b ((build u).run (belt (count u a))) := by
  constructor
  · intro n i _
    simp only [seed,code,if_pos (by omega : head u a-1-i<head u a)]
    congr 1
    omega
  intro i hi
  simp only [seed,if_neg (by omega : ¬head u a+i<head u a),
    if_pos (by omega : head u a+i<head u a+16)]
  congr 1
  omega

theorem intermediate (u v : List Stage) (a b : Bool) :
    run (seed (u++v) a b) (elapsed u) (head (u++v) a+movement u+8)=answer u b := by
  have r := prepared (u++v) a b
  rw [BranchLoop.append] at r
  have h := (BranchLoop.once u r).state 8 (by decide)
  exact h.symm.trans (by cases answer u b <;> rfl)

theorem connected (u : List Stage) (a b : Bool) :
    Linked (run (seed u a b) (elapsed u)) (count u a) (answer u b) := by
  have h := BranchLoop.once u (prepared u a b)
  rw [head,Int.sub_add_cancel] at h
  exact ⟨fun i => h.strip (i+1) i (by omega),h.state⟩

theorem reports (u : List Stage) (a b : Bool) (t : Nat) :
    pulse.fires (run (seed u a b) t) ↔
      time (elapsed u) a≤t ∧ (t-time (elapsed u) a)%17=0 ∧ answer u b=a :=
  handoff (connected u a b) t

theorem detects (u : List Stage) (a b : Bool) :
    pulse.eventually (seed u a b) ↔ answer u b=a := by
  constructor
  · rintro ⟨t,h⟩
    exact ((reports u a b t).mp h).2.2
  intro v
  exact ⟨time (elapsed u) a,(reports u a b _).mpr ⟨Nat.le_refl _,by simp,v⟩⟩

private def length (n : Nat) : List Stage → Nat
  | [] => n
  | s::u => room s.ops+(length n u+143*duration s)

private theorem block_tail {v : Preload.Bits} {n : Nat} (h : Tailed v n)
    (u : List Weighted.Op) : Tailed (block u v) (room u+n) := by
  intro i
  rw [block,if_neg (by unfold room;omega),if_neg (by unfold room;omega),
    show room u+n+i-(Weighted.cells u+67)=n+i by unfold room;omega]
  exact h i

private theorem build_tail {v : Preload.Bits} {n : Nat} (h : Tailed v n)
    (u : List Stage) : Tailed ((build u).run v) (length n u) := by
  induction u with
  | nil => exact h
  | cons s u ih =>
    rw [build_run,length]
    apply block_tail
    have p := ih.plan (Preload.sample s.slot)
    rw [show 12*Preload.sample s.slot=duration s by
      unfold duration Preload.sample Countdown.tick;omega] at p
    exact p

def span (u : List Stage) (a : Bool) :=
  let m := count u a
  length (326*m+extent (216*m)) u

theorem background (u : List Stage) (a : Bool) : Tailed (code u a) (span u a) := by
  apply build_tail
  intro i
  rw [belt,if_neg (by omega),show 326*count u a+extent (216*count u a)+i-326*count u a =
    extent (216*count u a)+i by omega]
  exact TritLatch.outside _ _ _

/-- The first bit is the physical input register, the rest describe stage data. -/
def encoding (load : List Bool → List Stage) (a : Bool) : Encoding where
  left := Latched.encode.left
  right := ⟨[false],by decide⟩
  start w := head (load w.tail) a-↑(span (load w.tail) a)
  data w :=
    let u := load w.tail
    List.ofFn fun i : Fin (span u a+16) =>
      seed u a (w.head?.getD false) (head u a-↑(span u a)+i.val)

theorem physical (load : List Bool → List Stage) (a : Bool) (w : List Bool) :
    (encoding load a).row w=seed (load w.tail) a (w.head?.getD false) := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · rename_i h
    rw [Latched.left_at,←background (load w.tail) a]
    simp only [seed,if_pos (by omega : i<head (load w.tail) a)]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  simp only [Period.read,seed,if_neg (by omega : ¬i<head (load w.tail) a),
    if_neg (by omega : ¬i<head (load w.tail) a+16)]
  simp

theorem accepts (load : List Bool → List Stage) (a : Bool) (w : List Bool) :
    pulse.eventually ((encoding load a).row w) ↔
      answer (load w.tail) (w.head?.getD false)=a := by
  rw [physical,detects]

theorem conditional (w : Polynomial.Inputs) (cs : List Branch.Cmd) (a b : Bool) (t : Nat) :
    let u := Branch.compile w cs
    pulse.fires (run (seed u a b) t) ↔
      time (elapsed u) a≤t ∧ (t-time (elapsed u) a)%17=0 ∧ Branch.value w cs b=a := by
  dsimp only
  rw [reports,Branch.semantics]

theorem branches (input : List Bool → Polynomial.Inputs) (cs : List Branch.Cmd)
    (a b : Bool) (w : List Bool) :
    pulse.eventually ((encoding (fun z => Branch.compile (input z) cs) a).row (b::w)) ↔
      Branch.value (input w) cs b=a := by
  rw [accepts]
  exact iff_of_eq (congrArg (fun x => x=a) (Branch.semantics _ _ _))

end Rule30.BranchAlarm
