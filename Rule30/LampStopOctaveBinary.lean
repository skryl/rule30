import Rule30.LampStopOctaveThree
import Rule30.LampStopOctaveCompiler

/-!
Two ordinary binary words, most significant bit first. X names the
axis of instruction one and Y the other axis. Every input bit chooses
one transition from two fixed tables. The installer never computes
a counter test or a program branch. Two extra s34 slots make an
identity at the junction and leave room for a single-site diagnostic.
-/
namespace Rule30.LampStop.Octave.Three
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)

def pack (r : Reg) : Fin 8 :=
  ⟨4*r.1.toNat+2*r.2.1.toNat+r.2.2.toNat,by
    rcases r with ⟨b,c,d⟩
    cases b <;> cases c <;> cases d <;> decide⟩

def unpack (i : Fin 8) : Reg := (i.val.testBit 2,i.val.testBit 1,i.val.testBit 0)

theorem unpack_pack (r : Reg) : unpack (pack r)=r := by
  rcases r with ⟨b,c,d⟩
  cases b <;> cases c <;> cases d <;> decide

def value (u : List Bool) := u.foldl extend 0
def count (x : Nat) : Fin 8 := ⟨min x 3,by omega⟩
def shift (b : Bool) (i : Fin 8) := count (extend i.val b)
def stream (f : Bool → Fin 8 → Fin 8) (u : List Bool) :=
  u.flatMap (fun b => compile (f b))

def seam : List Op := [.s34,.s34]

theorem seam_same : ∀i,execute seam i=i := by decide +kernel

theorem stream_cons (f : Bool → Fin 8 → Fin 8) (u : List Bool) (b : Bool) (i : Fin 8) :
    execute (stream f (b::u)) i=execute (stream f u) (f b i) := by
  rw [stream,List.flatMap_cons,execute_append,correct]
  rfl

theorem width (f : Bool → Fin 8 → Fin 8) (u : List Bool) :
    (stream f u).length=120*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [stream,List.flatMap_cons,List.length_append,←stream,size,ih,List.length_cons]
    omega

theorem counted (u : List Bool) (x : Nat) :
    execute (stream shift u) (count x)=count (u.foldl extend x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih =>
    have e : shift b (count x)=count (extend x b) := by
      apply Fin.ext
      simp only [count,shift,extend]
      omega
    rw [stream_cons,e,ih,List.foldl_cons]

variable {Q : Type} (p : Program Q) (q : Q)

def enter (i : Fin 8) := pack (register p q i.val 0)
def listen (b : Bool) (i : Fin 8) := pack (receive p q b (unpack i))
def select (i : Fin 8) : Fin 8 :=
  if Twin.mode (p (output p q (unpack i)))=.halt then 1 else 0

def body (v : List Bool) := compile (enter p q) ++ stream (listen p q) v
def tail (v : List Bool) := body p q v ++ compile (select p q)
def script (u v : List Bool) := stream shift u ++ seam ++ tail p q v

theorem heard (v : List Bool) (x y : Nat) :
    execute (stream (listen p q) v) (pack (register p q x y))=
      pack (register p q x (v.foldl extend y)) := by
  induction v generalizing y with
  | nil => rfl
  | cons b v ih =>
    rw [stream_cons,listen,unpack_pack,receive_ok,ih,List.foldl_cons]

theorem body_ok (v : List Bool) (x : Nat) :
    execute (body p q v) (count x)=pack (register p q x (value v)) := by
  rw [body,execute_append,correct,enter,count]
  dsimp only
  rw [capped,heard]
  rfl

theorem code_length (u v : List Bool) :
    (script p q u v).length=120*(u.length+v.length+2)+2 := by
  simp only [script,tail,body,seam,List.length_append,List.length_cons,List.length_nil,width,size]
  omega

variable (s : Two.Config Q)
def Fits (u v : List Bool) :=
  let d := Twin.axis (p s.pc)
  value u=Twin.value s d ∧ value v=Twin.value s (!d)
def final := Two.step p (Two.step p (Two.step p s))

theorem readout (u v : List Bool) (fit : Fits p s u v) :
    output p s.pc (unpack (execute (stream shift u ++ seam ++ body p s.pc v) 0))=
      (final p s).pc := by
  rw [execute_append,execute_append,seam_same]
  have a : execute (stream shift u) 0=count (value u) := counted u 0
  rw [a,body_ok,unpack_pack,fit.1,fit.2]
  exact output_ok p s

theorem verdict (u v : List Bool) (fit : Fits p s u v) :
    execute (script p s.pc u v) 0=1 ↔ Two.stopped p (final p s) := by
  rw [script,tail,←List.append_assoc,execute_append,correct,select,readout p s u v fit,Two.stopped]
  cases p (final p s).pc <;> simp [Twin.mode]

end Rule30.LampStop.Octave.Three
