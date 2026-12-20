import Rule30.LampStopBankGate

/-!
Track's leading output is local to the old leading symbol and the
broadcast bit. In prefix mode the first incoming parity is false.
The end table therefore depends only on the initial head and the
two bits produced on the run. No successor word is supplied.
-/
namespace Rule30.LampStop.Bank
open TrackSpool
open TrackSpool.Quad (Q)
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {α : Type} (c : Controller α)

def command (x : α) (p : Bool) :=
  argument c x (if c.kind x=.broadcast then p else false)

def nextHead (x : α) (p : Bool) := (c.output (command c x p) x).headD x

def stop (x : α) (q : Q) :=
  let y := nextHead c x q.lo
  let z := nextHead c y q.hi
  decide (c.kind x=.halt) || decide (c.kind y=.halt) || decide (c.kind z=.halt)

def testHead : List α → Q → Bool
  | [] => fun _ => true
  | x::_ => stop c x

def code (w : List α) := board zero (both c w) (testHead c w)

def Halt2 (w : List α) := Track.kind c w=.halt ∨ Track.kind c (Track.step c w)=.halt ∨
  Track.kind c (Track.step c (Track.step c w))=.halt

def Continues (w : List α) := Track.kind c w≠.halt → Ready c (Track.step c w)

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {x : α} {xs w : List α}
  {v : List (Sym α)}
include ne

theorem next (g : Packed true (x::xs) v) (e : Ready c (x::xs)) (l : c.kind x≠.halt) :
    ∃ ys, Track.step c (x::xs)=nextHead c x (Duo.carry c false v)::ys := by
  let p := Duo.carry c false v
  have r : ∃ t,Track.step c (x::xs)=c.output (command c x p) x++t := by
    rw [Track.step,Track.kind,command,argument]
    cases d : c.kind x with
    | halt => contradiction
    | localStep => exact ⟨_,rfl⟩
    | «prefix» =>
      simp only [sweep,Bool.false_xor,↓reduceIte,reduceCtorEq]
      exact ⟨_,rfl⟩
    | broadcast =>
      have k := Duo.broadcast g (fun y u => (e.2.1 y u).trans d) (e.2.2.2 d)
      simp only [p,k,↓reduceIte,List.flatMap_cons]
      exact ⟨_,rfl⟩
  obtain ⟨t,r⟩ := r
  obtain ⟨y,u,q⟩ := List.exists_cons_of_ne_nil (ne x (command c x p) l)
  refine ⟨u++t,?_⟩
  change _=(c.output (command c x p) x).headD x::(u++t)
  rw [r,q];rfl

variable (a : Alphabet α)
include a

theorem verdict (g : Packed true w v) (e : Ready c w) (f : Continues c w) :
    testHead c w (scan zero (both c w))=true ↔ Halt2 c w := by
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil e.1
  rw [flags c a g e,testHead,stop,Halt2,Track.kind]
  simp only [Bool.or_eq_true,decide_eq_true_eq,or_assoc]
  by_cases d : c.kind x=.halt
  · simp only [d,true_or,eq_self]
  obtain ⟨ys,r⟩ := next c ne g e d
  have z := f d
  have t := (Duo.fresh a c ne g e d).1
  rw [r] at z t ⊢
  rw [Track.kind]
  by_cases y : c.kind (nextHead c x (Duo.carry c false v))=.halt
  · simp only [y,eq_self,true_or,or_true]
  obtain ⟨u,h⟩ := next c ne t z y
  rw [h,Track.kind]

theorem answer (g : Packed true w v) (e : Ready c w) (f : Continues c w) (t : Nat) :
    HiddenTile.Register.detector.fires (run (code c w) t) ↔
      t=date (2*w.length) ∧ Halt2 c w := by
  rw [code,fires,short,verdict c ne a g e f]

theorem detects (e : Ready c w) (f : Continues c w) (t : Nat) :
    HiddenTile.Register.detector.fires (run (code c w) t) ↔
      t=date (2*w.length) ∧ Halt2 c w := by
  exact answer c ne a (Track.initial (w:=w) e.1) e f t

end Rule30.LampStop.Bank
