import Rule30.FlareBobbinMatchGate

/-! When both independent tracks mark the same period, one packet misses and the next one trips the receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open ForwardLoom.Bobbin.Machine (Wire)
open Pulse (Word)
open Center.Reverse (word)
open Center (word_bit)
open Fast (Clock Top)
open Port (Rest)
open Resend (opened)
open Resend.Train (packet)
set_option Elab.async false
variable {i j k t r n : Nat} {x : Row} {a : Int} {w : Word} {u v : Bool}

def pair (i : Nat) := decide (i=61 ∨ i=96)
def gateBit (j : Nat) := decide (j=0)
def dataBit (j : Nat) := decide (j≠0 ∧ j<8)

private theorem traceOk : Resend.Train.trace pair 0 9 (tile true true)=true := by
  decide +kernel

private theorem samples : Resend.scan gateBit dataBit 0 9 (tile true true)=true := by
  decide +kernel

theorem Face.packets (p : Face x n true true) (l : t≤96) :
    packet (run x t) (site n) ↔ t=61 ∨ t=96 := by
  have h := Resend.Train.complete (restRef n true true).ready.armed
    (topRef n true true) traceOk t (by omega)
  rw [packet,Nat.zero_add,pair,decide_eq_true_eq] at h
  rw [packet,p.window (by omega),h]

theorem Face.bits (p : Face x n true true) (l : j≤8) :
    run x (11*j+9) (site n+9)=gateBit j ∧ run x (11*j+9) (site n+10)=dataBit j := by
  have h := Resend.checked (restRef n true true).ready.armed (topRef n true true)
    samples j (by omega)
  rw [Nat.zero_add] at h
  exact ⟨(p.cell (by omega)).trans h.2.1,(p.cell (by omega)).trans h.2.2⟩

theorem Face.open (p : Face x n true true) : opened x (site n) 1 :=
  (p.bits (j:=1) (by decide)).1

theorem Face.pulse (p : Face x n true true) : Port.firstPulse x (site n) 97 := by
  apply p.rest.start (j:=8)
  refine ⟨p.bits (j:=8) (by decide),?_⟩
  intro i l h
  have v := p.bits (j:=i) (by omega)
  by_cases e : i=0
  · subst i; exact Bool.false_ne_true (h.1.symm.trans v.1)
  have w := v.2.symm.trans h.2
  rw [dataBit,decide_eq_true (And.intro e l)] at w
  contradiction

theorem Face.send (p : Face x n true true) :
    ForwardLoom.Bobbin.Machine.retry x n :=
  ⟨0,0,1,61,96,.start p.rest,p.open,by decide,by decide,
    (p.packets (by decide)).mpr (.inl rfl),
    (p.packets (by decide)).mpr (.inr rfl),by decide⟩

theorem Face.catch (p : Face x n true true) :
    ¬Port.pulse (run x 62) (site n) ∧ Port.pulse (run x 97) (site n) :=
  ⟨p.pulse.2 _ (by decide),p.pulse.1⟩

theorem Face.date (p : Face x n true true) :
    first x (128+26*n) ∧ Column.initialPair x (126+26*n) ∧
    Column.Heartbeat.breaks x (127+26*n) := by
  have h := (p.rest.delay (128+26*n)).mpr ⟨97,p.pulse,by omega⟩
  rw [Column.time p.rest.ready.armed,Column.Heartbeat.first_miss p.rest.ready.armed,
      show 126+26*n+2=128+26*n by omega,show 127+26*n+1=128+26*n by omega]
  exact ⟨h,h,h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
