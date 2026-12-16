import Rule30.QueueDialFold

/-! Regenerate a complete word at each round, finally running the
literal parity phase test. The number of commands before the test
is determined by depth and input length alone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
open Compass.Pulse (Word)
open QueueVeto
open Flare.Focus.Path (plus)
open Ladder (Emits)

def width (d n : Nat) := (layer d (List.replicate n false) false).length
def budget : Nat → Nat → Nat
  | 0,n => width 0 n+Parity.size n
  | d+1,n => width (d+1) n+budget d n

variable (d : Nat) (w : Word) (b : Bool)

theorem tall : (layer d w b).length=width d w.length :=
  (uniform w b (List.replicate w.length false) false (by simp) d).1

theorem span (n : Nat) : width 0 n=12*n+10 := by
  rw [width,layer,(stable _ _).1,List.length_replicate]

theorem multiple (n : Nat) : (width d n)%2=0 := by
  cases d
  · rw [span];omega
  exact Braid.even (legal _ _ _)

theorem lengths (n : Nat) :
    budget d n%2=0 ∧ n≤budget d n ∧ width d n+4≤budget d n := by
  induction d with
  | zero => rw [budget,span,Parity.size];omega
  | succ d ih => rw [budget];have := multiple (d+1) n;omega

theorem pass {u v : Word} (h : Emits u v) :
    iterateSource CTS.next (Copper.Pad.first u) u.length=Copper.Pad.first v := by
  simpa only [List.append_nil,List.nil_append] using h []

theorem next :
    iterateSource CTS.next (Copper.Pad.first (layer (d+1) w b)) (width (d+1) w.length)=
      Copper.Pad.first (layer d w b) := by
  rw [←tall _ _ b]
  exact pass (regenerated w b d)

theorem decideParity :
    iterateSource CTS.next (Copper.Pad.first (Parity.produced w b)) (Parity.size w.length)=
      Copper.Pad.first (Parity.result (Parity.bit w b)) := by
  have h := Parity.completed w b
  rw [Parity.finish,Parity.current,Flare.Focus.Path.state,plus] at h
  change iterateSource CTS.next (Parity.current w b (Parity.count w.length)) _=_ at h
  rwa [Parity.generated] at h

theorem tested :
    iterateSource CTS.next (Copper.Pad.first (layer d w b)) (budget d w.length)=
      Copper.Pad.first (Parity.result (Parity.bit w b)) := by
  induction d with
  | zero =>
    rw [budget,plus,←tall _ _ b,layer,pass (aligned _ _),decideParity]
  | succ d ih => rw [budget,plus,next,ih]

def pad (m : Nat) := 15*m+16
def input (d : Nat) (w : Word) (b : Bool) :=
  Parity.copies (pad (budget d w.length))++layer d w b
def label (d : Nat) (w : Word) := w++Parity.copies (budget d w.length-w.length)

theorem sizeLabel : (label d w).length=budget d w.length := by
  rw [label,List.length_append,Parity.copies,List.length_replicate]
  have := lengths d w.length;omega

theorem bit : Parity.bit (label d w) b=Parity.bit w b := by
  have h (i : Nat) : Parity.total (Parity.copies i)=0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show Parity.copies (i+1)=false::Parity.copies i from List.replicate_succ,
        Parity.total,ih];rfl
  rw [Parity.bit,label,Parity.joined,h,Nat.add_zero]
  rfl

theorem compare :
    Frontier.length (label d w).length<(input d w b).length ∧
    (input d w b).length+4≤Frontier.command (label d w).length := by
  rw [sizeLabel,(Frontier.geometry _).1,(Frontier.geometry _).2.1,input,
    List.length_append,Parity.copies,List.length_replicate,tall,pad]
  have := lengths d w.length
  omega

theorem entered :
    iterateSource CTS.next (Copper.Pad.first (input d w b)) (pad (budget d w.length))=
      Copper.Pad.first (layer d w b) := by
  have e : Parity.odd (pad (budget d w.length))=false := by
    have := lengths d w.length
    rw [Parity.odd,decide_eq_false (by unfold pad;omega)]
  have h := Parity.clear false (pad (budget d w.length)) (layer d w b)
  rw [e] at h
  exact h

theorem completed :
    iterateSource CTS.next (Copper.Pad.first (input d w b)) (Frontier.command (label d w).length)=
      Copper.Pad.first (Parity.result (Parity.bit (label d w) b)) := by
  rw [bit,sizeLabel,(Frontier.geometry _).1,
    show 16*budget d w.length+16=pad (budget d w.length)+budget d w.length by unfold pad;omega,
    plus,entered,tested]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
