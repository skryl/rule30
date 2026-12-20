import Rule30.BobbinLogicTailMirrorCarryCall

/-! A live stored bit decides between source exhaustion and an
arbitrary continuation on the unbounded population. The compiler
takes the requested continuation once, independently of the bit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Call
open HiddenTile.Ivy.Fifo (line)
open Drift (Sends)
open Latch (writeState)
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 18000

def script (v : Tape) := writeState 1 ⟨1,encode v⟩
def after (n : Nat) (v : Tape) := State.mk 4 (ones (n+2)++([2]++v))
def input (r : Bank) (t : List Op) (v : Tape) := Gate.word r t .start (script v)

theorem direct (v : Tape) : send 1 (script v)=⟨1,encode v⟩ := Latch.state _ _

theorem rotated (v : Tape) : send 4 (script v)=⟨4,Suffix.rotate 3 (encode v)⟩ := by
  have a : (send 4 (script v)).ones=Suffix.rotate 3 (encode v) := by
    have g := Suffix.translate (script v) 3 1
    rw [direct] at g
    exact g
  have b := Action.translate (script v) 1
  rw [direct] at b
  have c : (send 0 (script v)).write=0 :=
    (show ∀p : Digit,1=1+p → p=0 by decide) _ b
  have d := Action.translate (script v) 4
  rw [c] at d
  cases e : send 4 (script v) with
  | mk p w =>
    rw [e] at a d
    change w=Suffix.rotate 3 (encode v) at a
    change p=4 at d
    rw [a,d]

theorem rise (n : Nat) : send 1 (ones n)=⟨1,threes n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ones,List.replicate_succ,threes,List.replicate_succ]
    exact congrArg (pre [3]) ih

theorem stop (n : Nat) (v : Tape) :
    (turns (Gate.result ⟨n,false⟩ .start (script v)) 2).ones=[] := by
  change (turn (turn (pre (ones n++[1]) (send 1 (script v))))).ones=[]
  rw [direct]
  change (turn (send 1 ((ones n++[1])++encode v))).ones=[]
  rw [show ones n++[1]=ones (n+1) from (ones_add n 1).symm,send.append,rise]
  change (turn (pre _ (send 1 _))).ones=[]
  rw [dead]
  change (send 2 (threes _++threes _)).ones=[]
  rw [←add]
  have h := Release.addAge [] (n+1+(7+size v+26)) 2
  rw [List.append_nil,send.nil] at h
  exact congrArg State.ones h

theorem resume (n : Nat) (v : Tape) :
    turns (Gate.result ⟨n,true⟩ .start (script v)) 6=after n v := by
  have a : Sends route [1] route [1] := by apply Reel.sound;decide +kernel
  have b : Sends route [4] enter [1,2] := by apply Reel.sound;decide +kernel
  have g := ((keep a n).join (a.join b)).join (active v)
  have e := Scale.closes (p:=4) (q:=4)
    (a:=(ones n++([1]++[4]))++Suffix.rotate 3 (encode v)) (i:=route)
    (by rw [g.1];rfl)
  rw [g.2] at e
  have l : Gate.result ⟨n,true⟩ .start (script v)=
      ⟨4,(ones n++([1]++[4]))++Suffix.rotate 3 (encode v)⟩ := by
    unfold Gate.result
    rw [show Gate.cursor .start (Bank.low ⟨n,true⟩)=4 from rfl,rotated]
    rfl
  have y : (ones n++([1]++[1,2]))++v=ones (n+2)++([2]++v) := by
    rw [ones_add]
    simp only [List.append_assoc]
    rfl
  rw [y] at e
  rw [l]
  exact e

theorem returnAt {r : Bank} {t : List Op} (h : (execute r t).low=true) (v : Tape) :
    let w := input r t v
    read w (stamp w (elapsed t+28))=after (execute r t).units v := by
  dsimp only
  rw [Fifo.exact,input,show elapsed t+28=elapsed t+(Gate.clock .start).length+6 from
    by rw [Nat.add_assoc];rfl,turns.add,Gate.run]
  cases e : execute r t with
  | mk n b =>
    rw [e] at h
    change b=true at h
    subst b
    exact resume _ _

theorem determine (r : Bank) (v : Tape) :
    drains (Gate.result r .start (script v)) ↔
      r.low=false ∨ drains (after r.units v) := by
  rcases r with ⟨n,b⟩
  cases b with
  | false => exact iff_of_true ⟨2,stop n v⟩ (.inl rfl)
  | true =>
    rw [Depth.drop _ 6,resume]
    simp

theorem halt (r : Bank) (t : List Op) (v : Tape) :
    (∃i,line source (input r t v) i=[]) ↔
      (execute r t).low=false ∨ drains (after (execute r t).units v) := by
  rw [input,Gate.halt,determine]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Call
