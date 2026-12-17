import Rule30.BobbinLogicMemoryPair
import Rule30.BobbinLogicMemorySwitch

/-! An optional stored high survives all the holding sweeps and
turns into a single 3 at release. It shifts every subsequent packet
by one. Both continuations end with no extra residue. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open HiddenTile.Ivy.Fifo (Word)
open Exact (key unlock)
set_option Elab.async false

def first (x : State) := key 3 ⟨3,key 3 x⟩
def second (y : State) := key 0 ⟨3,key 3 ⟨y.write+4,y.ones⟩⟩

def payload (x y : State) := packet (first x) (second y)

def program (x y : State) : Word := steer 3 1 (payload x y)

def branch (w : Tape) (b : Bool) : State :=
  if b then ⟨2,Suffix.rotate 1 w++[2,4]⟩ else ⟨1,w++[1,3]⟩

theorem fire (w : Tape) (b : Bool) :
    turn ⟨3,middle (select b (steer 3 1 w))++[0,1]⟩=branch w b := by
  have a : send 3 (middle (steer 3 1 w))=⟨1,w⟩ := unlock _ ⟨1,w⟩
  cases b
  · change send 3 (middle (steer 3 1 w)++[0,1])=_
    rw [send.append,a]
    change pre w (send 1 [0,1])=_
    rw [show send 1 [0,1]=⟨1,[1,3]⟩ by decide];rfl
  let v := middle (steer 3 1 w)
  have g : send 4 v=⟨2,Suffix.rotate 1 w⟩ := by
    have u : (send 4 v).ones=Suffix.rotate 1 w := by
      have f := Suffix.translate v 1 3
      change (send 4 v).ones=Suffix.rotate 1 (send 3 v).ones at f
      rw [show send 3 v=_ from a] at f
      exact f
    have e : (send 4 v).write=2 := by
      have p : (send 3 v).write=1 := congrArg State.write a
      rw [Affine.endAt] at p ⊢
      exact (show ∀i : Digit,3+i=1 → 4+i=2 by decide) _ p
    exact (show ∀s : State,s.write=2 → s.ones=Suffix.rotate 1 w →
      s=⟨2,Suffix.rotate 1 w⟩ from fun ⟨_,_⟩ p q => by
        simp only at p q;rw [←p,←q]) _ e u
  change send 3 (3::(v++[0,1]))=_
  rw [send.cons]
  change send 4 (v++[0,1])=_
  rw [send.append,g]
  change pre _ (send 2 [0,1])=_
  rw [show send 2 [0,1]=⟨2,[2,4]⟩ by decide];rfl

theorem first.clean (x : State) : turns ⟨3,first x⟩ 2=x := by
  change turn (send 3 (key 3 ⟨3,key 3 x⟩))=_
  rw [unlock]
  exact unlock _ _

theorem second.clean (y : State) : turns ⟨0,second y++[0]⟩ 2=y := by
  change turn (send 0 (second y++[0]))=_
  rw [second,send.append,unlock]
  change send 3 (key 3 ⟨y.write+4,y.ones⟩++[3])=_
  rw [send.append,unlock]
  change pre y.ones (send (y.write+4) [3])=_
  rw [send.cons]
  change (⟨y.write+4+1,y.ones++[]⟩ : State)=y
  rw [(show ∀d : Digit,d+4+1=d by decide) _,List.append_nil]

theorem branch.clean (x y : State) (b : Bool) :
    turns (branch (payload x y) b) 6=if b then y else x := by
  have p : pair (payload x y) (first x) (second y) := packet.valid _ _
  rw [show 6=4+2 by rfl,turns.add]
  cases b
  · change turns (turns ⟨1,payload x y++[1,3]⟩ 4) 2=x
    rw [p.first,first.clean]
  change turns (turns ⟨2,Suffix.rotate 1 (payload x y)++[2,4]⟩ 4) 2=y
  rw [p.second,second.clean]

theorem selected (t : Nat) (x y : State) (b : Bool) :
    turns (state (timer t) t (select b (program x y))) (t+2)=
      branch (payload x y) b := by
  rw [turns,launched]
  exact fire _ _

theorem result (t : Nat) (x y : State) (b : Bool) :
    turns (state (timer t) t (select b (program x y))) (t+8)=if b then y else x := by
  rw [show t+8=t+2+6 by omega,turns.add,selected,branch.clean]

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
