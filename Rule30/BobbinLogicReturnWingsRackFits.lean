import Rule30.BobbinLogicReturnWingsRackCode

/-! Direct controller equations over all 32 sweeps. A new controller
need not reproduce any particular preimage used by the compiler.
Only its phase histories and its final words matter here. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
open Drift (Sends)
set_option Elab.async false

structure Entry where
  first : Bool
  lastPhase : Digit
  out : Bool → Tape

def initial : Entry := ⟨true,0,fun _ => []⟩
def afterGap (front : Bool) (f : Bool → Code) : Entry :=
  ⟨false,cursor front,fun b => side front ++ f b 0⟩

def sourcePath (e : Entry) (b : Bool) := port 0 e.first b ++ [e.lastPhase]
def lanePath (front b : Bool) := inside 0 b ++ [cursor front]
def endPath (b : Bool) : Tape := boundary 0 b 0 ++ [1]

def beginWord (front b : Bool) := guard front ++ Reel.ticks (marker front) (fill b)

def Fits (e : Entry) (f : Bool → Code) (a : Bool → Data) (g : Code) : Nat → Prop
  | 0 => ∀b,Sends (sourcePath e b) (g 0) (endPath b)
      (e.out b ++ chain e.first (f b) (a b))
  | n+1 => (∀b,Sends (sourcePath e b) (g 0) (lanePath e.first b)
        (e.out b ++ beginWord e.first b)) ∧
      Fits (afterGap e.first f) (fun b => next (f b)) a (next g) n

theorem retype (front b : Bool) (n : Nat) :
    Sends (lanePath front b) (right n)
      (port 0 false b ++ [cursor front]) (Reel.ticks (marker front) (update 0 n b)) := by
  have u : Sends [cursor front] [2] [cursor front] [marker front] := by
    cases front <;> exact ⟨rfl,rfl⟩
  exact (store 0 n b).thenRun (Reel.copies u _)

theorem lanes {e : Entry} {f : Bool → Code} {a : Bool → Data} {g : Code}
    {ns : Data} (h : Fits e f a g ns.length) (b : Bool) :
    Sends (sourcePath e b) (g 0 ++ chain false (next g) ns) (endPath b)
      (e.out b ++ chain e.first (f b) (ns.map (advance b) ++ a b)) := by
  induction ns generalizing e f g with
  | nil =>
    rw [chain,List.append_nil]
    exact h b
  | cons n ns ih =>
    rw [List.length_cons,Fits] at h
    have t := ((h.1 b).join (retype e.first b n)).join (ih h.2)
    have z : segment e.first (advance b n)=
        guard e.first ++ Reel.ticks (marker e.first) (advance b n) ++ side e.first := by
      cases e.first <;> rfl
    have v : Reel.ticks (marker e.first) (advance b n)=
        Reel.ticks (marker e.first) (fill b) ++ Reel.ticks (marker e.first) (update 0 n b) := by
      rw [←Reel.ticks_add,correction]
    simp only [chain,List.map_cons,List.cons_append,z,v,List.append_assoc]
    simpa only [afterGap,beginWord,List.append_assoc] using t

theorem transferred {x : Nat} {b : Bool} (h : Hits 0 x b) {f : Bool → Code}
    {a : Bool → Data} {g : Code} {ns : Data} (c : Fits initial f a g ns.length) :
    turns (deck g (x::ns)) 32=deck (f b) (ns.map (advance b) ++ a b) := by
  have d := ((head h).thenRun (Sends.empty [0])).join (lanes c b)
  have e := Scale.closes (a:=(deck g (x::ns)).ones) (i:=start 0 b ++ [0])
      (p:=1) (q:=1) (by
        change 1::Action.act (left x ++ (g 0 ++ chain false (next g) ns)) _=_
        rw [d.1,endPath,←List.cons_append,rotate])
  rw [List.length_append,size] at e
  exact e.trans (congrArg (State.mk 1) d.2)

theorem built (e : Entry) (p : Bool → Tape) (f : Bool → Code) (a : Bool → Data)
    (n : Nat) (z : ∀b,Sends [e.lastPhase] (p b) [cursor e.first] (e.out b)) :
    Fits e f a (build e.first p f a n) n := by
  induction n generalizing e p f with
  | zero =>
    rw [Fits]
    intro b
    exact (stopWorks 0 e.first b (fun i =>
      ⟨0,p i ++ closeAt e.first (chain e.first (f i) (a i))⟩)).thenRun
        ((z b).join (closeStore e.first _))
  | succ n ih =>
    rw [Fits]
    constructor
    · intro b
      have u : Sends [cursor e.first] [2] [cursor e.first] [marker e.first] := by
        cases e.first <;> exact ⟨rfl,rfl⟩
      have y := (Sends.row (Compare.generate (guard e.first) (cursor e.first))).join
        (Reel.copies u (fill b))
      exact (gapWorks 0 e.first b (fun i => p i ++ openAt e.first i)).thenRun
        ((z b).join y)
    exact ih (afterGap e.first f) (fun b => past e.first (f b))
      (fun b => next (f b)) (fun _ => closeStore _ _)

theorem prepared (f : Bool → Code) (a : Bool → Data) (n : Nat) :
    Fits initial f a (prepare n f a) n :=
  built initial (fun _ => []) f a n (fun _ => Sends.empty _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
