import Rule30.BobbinLogicTailMirrorSource

/-! A continuation for the two independent Mirror operands. The
program is added after both operands. The existing comparison
keeps its two mismatch regimes and launches an arbitrary state
on equality. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Compare
open HiddenTile.Ivy.Fifo (Word)
open Tail.Mirror
set_option Elab.async false

def packet (p d : Digit) : Tape :=
  let k := (d+4-p).val
  List.replicate k 3 ++ [2] ++ List.replicate (5-k) 3

def place (w : Tape) (p : Digit) := w.flatMap (packet p)

def ready (s : State) := place s.ones 4 ++ List.replicate (s.write+1 : Digit).val 3
def guard (s : State) := place (ready s) 2

theorem generate (w : Tape) (p : Digit) : send p (place w p)=⟨p,w⟩ := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [place,List.flatMap_cons,send.append,← place]
    have a := (show ∀p d,send p (packet p d)=⟨p,[d]⟩ by decide +kernel) p d
    rw [a]
    exact congrArg (pre [d]) ih

theorem release (s : State) : send 4 (ready s)=s := by
  have a := (show ∀p : Digit,send 4 (List.replicate (p+1 : Digit).val 3)=⟨p,[]⟩
    by decide +kernel) s.write
  rw [ready,send.append,generate]
  change pre s.ones (send 4 _)=_
  rw [a]
  simp [pre]

def attach (x : State) (w : Tape) := State.mk x.write (x.ones++w)

theorem finish (s : State) : turns (attach (board [] []) (guard s)) 2=s := by
  change turn (send 2 ([2,2]++place (ready s) 2))=_
  rw [send.append,show send 2 [2,2]=⟨2,[3,3]⟩ by rfl]
  change turn (pre [3,3] (send 2 (place (ready s) 2)))=_
  rw [generate]
  change send 2 ([3,3]++ready s)=_
  rw [send.append,show send 2 [3,3]=⟨4,[]⟩ by rfl]
  exact release s

def layer (w : Tape) := w.flatMap eastCode

def carry : Nat → State → Tape
  | 0,s => guard s
  | n+1,s => layer (carry n s)

theorem safe (n : Nat) (s : State) : Over East (carry n s) := by
  cases n with
  | zero =>
    intro d h
    obtain ⟨k,_,e⟩ := List.mem_flatMap.mp h
    exact (show ∀k d,d∈packet 2 k → East d by decide +kernel) k d e
  | succ n =>
    intro d h
    obtain ⟨k,_,e⟩ := List.mem_flatMap.mp h
    exact (show ∀k d,d∈eastCode k → East d by decide) k d e

theorem first (a b : Bool) (x y : Word) : (turn (board (a::x) (b::y))).write=2 := by
  obtain ⟨l,_⟩ := westRows (westOK x)
  obtain ⟨u,_⟩ := eastRows (eastOK y) 2
  have t : send 2 (tag a b)=⟨2,(tag a b).map (fun _ => 3)⟩ := by cases a <;> cases b <;> rfl
  rw [board,west,east,List.append_assoc,←List.append_assoc (westMark a)]
  change (send 2 (_++(tag a b++_))).write=_
  rw [send.append,l]
  change (send 2 (tag a b++_)).write=_
  rw [send.append,t]
  exact congrArg State.write u

theorem advance (z : State) (g : (turn z).write=2) (w : Tape) (e : Over East w) :
    turns (attach z (layer w)) 2=
      attach (turns z 2) (w.map (shift (turns z 2).write)) := by
  obtain ⟨a,b⟩ := eastRows e (turns z 2).write
  have f : turn (attach z (layer w))=attach (turn z) (w.map eastMiddle) := by
    change send z.write (z.ones++w.flatMap eastCode)=_
    rw [send.append,←show turn z=send z.write z.ones from rfl,g,a]
    simp only [attach,g,pre]
  change turn (turn (attach z (layer w)))=_
  rw [f]
  change send (turn z).write ((turn z).ones++w.map eastMiddle)=_
  rw [send.append]
  change pre (turns z 2).ones (send (turns z 2).write (w.map eastMiddle))=_
  rw [b];rfl

def pair (x y : Word) (s : State) := attach (board x y) (carry y.length s)

theorem pop (a b : Bool) (x y : Word) (s : State) :
    turns (pair (a::x) (b::y) s) 2=
      attach (turns (board (a::x) (b::y)) 2)
        ((carry y.length s).map (shift (select a b))) := by
  have e := advance _ (first a b x y) _ (safe y.length s)
  rw [Tail.Mirror.pop] at e ⊢
  exact e

theorem equal (a : Bool) (x y : Word) (s : State) :
    turns (pair (a::x) (a::y) s) 2=pair x y s := by
  rw [pop,Tail.Mirror.same,show select a a=2 by simp [select],
    show shift 2=id by funext i;decide +revert,List.map_id]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Compare
