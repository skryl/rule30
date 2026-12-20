import Rule30.BobbinLogicTailPrimeWeightProbe

/-!
Finite scripts on the product of the register and counter. Every
prefix has a duration and width independent of the observed data.
All commands are concatenated literally, with no change of phase
needed to use an earlier or later register input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime.Weight
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

variable {x s : Tape} {n i : Nat} {a : Fin 5} {p : Op} {v : List Op}

def layout (v : List Op) := v.flatMap Op.tiles
def width (v : List Op) := (v.map Op.width).sum
def cost (v : List Op) := (v.map Op.cost).sum

def mode : List Op → Fin 5 → Fin 5
  | [],a => a
  | p::v,a => mode v (p.next a)

def amount : List Op → Fin 5 → Nat → Nat
  | [],_,i => i
  | p::v,a,i => amount v (p.next a) (p.value a i)

def Safe : List Op → Fin 5 → Nat → Prop
  | [],_,_ => True
  | p::v,a,i => p.legal a i ∧ Safe v (p.next a) (p.value a i)

theorem span_layout (v : List Op) : span (layout v)=width v := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    rw [layout,List.flatMap_cons,span_append,Op.span_tiles,←layout,ih]
    rfl

private theorem whole (v : List Op) (l : Safe v a i) :
    ∃ k, i+k=cost v+amount v a i ∧
      Trio.Panel (pattern a) (pattern (mode v a)) (tape (layout v)) (width v) k := by
  induction v generalizing a i with
  | nil => exact ⟨0,by simp [cost,amount], Trio.Logic.idle _⟩
  | cons p v ih =>
    rw [Safe,Op.legal] at l
    obtain ⟨t,u⟩ := p.timing a
    have g := Finger.compose p.code a
    rw [u,←Op.tiles,Op.span_tiles] at g
    obtain ⟨k,y,j⟩ := ih l.2
    refine ⟨Finger.delay p.code a+k,?_,?_⟩
    · change i+(Finger.delay p.code a+k)=
        p.cost+cost v+amount v (p.next a) (p.value a i)
      have d := l.1
      unfold Op.value at *
      omega
    · have r : tape (layout (p::v))=fun s => tape p.tiles (tape (layout v) s) := by
        funext s
        exact tape_append _ _ _
      rw [r]
      exact g.follow j

theorem run (v : List Op) (hn : 2≤n) (h : State x n i a)
    (l : drop x n=tape (layout v) s) (q : Safe v a i) :
    State (steps x (12*cost v)) (n+width v) (amount v a i) (mode v a) ∧
    drop (steps x (12*cost v)) (n+width v)=fillTrace (stack (cost v)) s := by
  obtain ⟨k,e,g⟩ := whole v q
  have t := cross g hn h l
  rw [e] at t
  refine ⟨State.delay ⟨t.1,t.2⟩,?_⟩
  rw [Repeat.before,show trace _ _ _=stack (cost v) from (Distance.split t.1).1,g.after l]

theorem waiting (w : List Tile) (s : Tape) (i : Nat) :
    fillTrace (stack i) (tape w s)=tape w (fillTrace (stack i) s) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have f : fillTrace (stack i) (place t (tape w s))=
        place t (fillTrace (stack i) (tape w s)) := by
      clear ih
      induction i with
      | zero => rfl
      | succ i hi =>
        rw [stack,Twin.train,fill_append,←show stack i=Twin.train history [] i from rfl,hi]
        have g := Repeat.packed history (place t (fillTrace history (fillTrace (stack i) (tape w s))))
        rw [passive,Repeat.unpacked] at g
        exact g
    rw [tape,tape,f,ih]

theorem sample (v w : List Op) (hn : 2≤n) (h : State x n i a)
    (l : drop x n=tape (layout (v++Op.read::w)) s) (q : Safe v a i) :
    steps x (12*cost v+192) (n+width v+265)=decide (0<amount v a i) := by
  rw [layout,List.flatMap_append,←layout,List.flatMap_cons,
    ←layout,tape_append,tape_append] at l
  obtain ⟨g,y⟩ := run v hn h l q
  rw [waiting] at y
  rw [steps_add]
  exact probeField (by omega) g y

end Field.Pair.Prime.Weight
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
