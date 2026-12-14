import Rule30.Quad.CommandTransfer

/-!
The complete growing register for the cyclic program. One step
changes the entire word deterministically. A register of length
r with a leading one has length r + 272 at the next instruction.
-/
namespace Rule30.Quad.Command
open Motion (Left Tape)
open Compact (processor driver wordOf body Suffix drive fromSample Last)
open ReturnMemory (Out)
open Packet Plan.Packed

def sampleWord (op : Op) (a : Nat) := drive a (bits op).1 8
def returned (a : Nat) := drive (fromSample a) 0x549fffd 27
def cycle (op : Op) (a : Nat) := returned (sampleWord op a)

def history (p : Program) (a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => cycle (current p k).op (history p a k)

variable {p q : Bool} {P : Program} {op : Op} {a m : Nat} {x : Row} {v : Tape}

theorem Input.packed (h : Input x (controller op v) p) (s : Suffix x 1 a) :
    Suffix (run x 8) 1 (sampleWord op a) := by
  apply Suffix.script (j:=0) s
  intro i hi
  have u := Probe.trace (qs:=issue op) (v:=sensor v) h.left (by decide : 0<13)
    (Motion.restrict h.inputs (test _ _ _)) i (by rw [length];exact hi)
  simpa only [issue,Motion.words,List.getElem_ofFn] using u

theorem Read.relay (h : Read x v) (s : Suffix x 1 a) :
    Suffix (run x 237) 1 (fromSample a) ∧
    Left (run x 237) 0 (head v) ∧ Out (run x 237) 0 (!(x 1)) := by
  have i := Adapter.input (j:=1) h
  have m := processor.execute (v:=plan v) (b:=x 1) i
  change Left (run (run x 10) 17) (-21) (plan v) ∧
    Out (run (run x 10) 17) (-21) (!(x 1)) at m
  have left : ∀ k, Preload.Before x 1 k (Adapter.entry (driver.run (plan v))) :=
    fun _ i _ => h i
  have g : Has x (-33) 34 Adapter.sensor :=
    (Adapter.written (a:=Adapter.sensor) (n:=34) left).1
  have start := Suffix.prepend (j:=(-33)) (n:=34) s g
  have k := start.after 10
  have d : driver.run (plan v) = Adapter.write body 14
      (Preload.rewind (wordOf false) 17 (plan v)) := by
    funext n
    rw [driver,FiniteDriver.Machine.combine,BranchLoop.rewind_run,
      FiniteDriver.Machine.delay_ok,Adapter.write]
  rw [d] at i
  have f : Has (run x 10) (-37) 14 body :=
    (Adapter.written (a:=body) (n:=14) i.strip).1
  have y := Suffix.prepend (j:=(-37)) (n:=14) k f
  have w := (y.after 17).back (j:=(-21)) (v:=head v) (n:=21) m.2 m.1 (top v)
  have z := m.2.advance (y:=head v) (k:=21) m.1 (top v)
  rw [←run_add,←run_add] at w z
  exact ⟨w,z.1,z.2⟩

theorem Read.word (h : Read x v) (s : Suffix x 1 a) :
    Suffix (run x 264) 1 (returned a) := by
  obtain ⟨z,l,r⟩ := h.relay s
  rw [show 264=237+27 by decide,run_add]
  apply Suffix.script (j:=0) z
  intro i hi
  have u := Probe.trace (qs:=recover) (v:=v) l (by decide : 0<13)
    (Motion.restrict r (covered _)) i hi
  simpa only [recover,Motion.words,List.getElem_ofFn] using u

theorem Input.cycle (h : Input x (controller op v) p) (s : Suffix x 1 a) :
    Suffix (run x 272) 1 (cycle op a) := by
  have m : Read (run x 8) v := h.run8.1
  have z := m.word (h.packed s)
  rwa [←run_add] at z

theorem whole (h : Input x P.wire p) (s : Suffix x 1 a) (n : Nat) :
    Suffix (run x (n*272)) 1 (history P a n) := by
  induction n with
  | zero => exact s
  | succ n ih =>
    rw [Nat.succ_mul,run_add,history]
    have z := continuing h n
    rw [(current P n).begin] at z
    exact z.cycle ih

theorem growing (h : Input x P.wire p) (s : Suffix x 1 a) (l : Last a m) (n : Nat) :
    Last (history P a n) (m+n*272) := by
  have e : Rightmost x (fun _ => false) (1+↑m) := by
    constructor
    · rw [←s m,l.1]
      simp
    intro i hi
    rw [show i=1+↑(i-1).toNat by omega,←s,l.2 _ (by omega)]
  have z := e.after (n*272)
  have zero (k : Nat) : run (fun _ => false) k=(fun _ => false) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih];rfl
  rw [zero] at z
  have t := whole h s n
  constructor
  · have y := z.1
    rw [t,show (1:Int)+↑(m+n*272)=1+↑m+↑(n*272) by omega]
    simpa using y
  intro i hi
  rw [t]
  exact z.2 _ (by omega)

end Rule30.Quad.Command
