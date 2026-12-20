import Rule30.BobbinLogicTailResonanceQuotientPulse

/-! The small controller can steer arbitrary data. The payload word is
encoded one symbol at a time, with the same code on both runs.
The source's own choice to go through six or twelve sweeps selects
one of two substitutions and the next write phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Twice
open Drift (Sends)
open Action (rep)
open Mirror.Latch (writeState)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000

def release (q : Digit) (x : Tape) :=
  writeState 3 ⟨2,writeState 3 ⟨q-1,x⟩⟩
def carry (x : Tape) := writeState 3 ⟨3,writeState 3 ⟨3,x⟩⟩

theorem combine (q : Digit) (x y : Tape) :
    carry x++release q y=release q (x++y) := by
  simp [carry,release,writeState,List.flatMap_append,List.append_assoc]

theorem releaseRun (q : Digit) (x : Tape) :
    turns ⟨3,release q x++head⟩ 2=⟨q,x⟩ := by
  change turn (send 3 (writeState 3 ⟨2,_⟩++head))=_
  rw [send.append,Mirror.Latch.state,pre]
  change send 3 (writeState 3 ⟨q-1,x⟩++[3])=_
  rw [send.append,Mirror.Latch.state,pre]
  change State.mk (q-1+1) (x++[])=_
  rw [show q-1+1=q by decide +revert,List.append_nil]

variable {α : Type}
def encode (f : Bool → α → Tape) (q : Bool → Digit) : List α → Tape
  | [] => select (fun b => release (q b) [])
  | x::v => select (fun b => carry (f b x))++encode f q v

theorem emit (f : Bool → α → Tape) (q : Bool → Digit) (v : List α) (b : Bool) :
    Sends (clock b) (encode f q v) (clock b) (release (q b) (v.flatMap (f b))) := by
  induction v with
  | nil => exact choose (fun i => release (q i) []) (fun _ => writable _) b
  | cons x v ih =>
    have e := (choose (fun i => carry (f i x)) (fun _ => writable _) b).join ih
    rw [combine] at e
    exact e

def count (b : Bool) := if b then 8 else 3
def launch (w : Tape) (b : Bool) :=
  Energy.literal 0 (writeState 0 ⟨0,w⟩++(controller++rep cell (count b)))

theorem entry (w : Tape) (b : Bool) :
    turns (scan 0 (launch w b)) 1=⟨4,w++(head++data b)⟩ := by
  rw [launch,Energy.install]
  change send 0 (writeState 0 ⟨0,w⟩++_)=_
  rw [send.append,Mirror.Latch.state]
  change pre w (state (count b))=_
  cases b
  · exact congrArg (pre w) middle
  · exact congrArg (pre w) initial

theorem once (f : Bool → α → Tape) (q : Bool → Digit) (v : List α) :
    let w := encode f q v
    read (launch w true) (stamp (launch w true) 7)=
      ⟨4,Action.below w long++(head++small)⟩ := by
  dsimp only
  rw [Fifo.exact,show 7=1+6 by rfl,turns.add,entry]
  let w := encode f q v
  have e := (emit f q v true).1
  change Action.act w (long++short)=long++short at e
  rw [Action.extend] at e
  have g : Sends long w long (Action.below w long) :=
    ⟨List.append_inj_left e (Action.length ..),rfl⟩
  have h := g.join firstPass
  have k := Fifo.Scale.closes (p:=4) (q:=4) (i:=long) (a:=w++(head++large))
    (by rw [h.1];rfl)
  rw [h.2] at k
  exact k

theorem rewrite (f : Bool → α → Tape) (q : Bool → Digit) (v : List α) (b : Bool) :
    turns (scan 0 (launch (encode f q v) b)) (1+(clock b).length+2) =
      ⟨q b,v.flatMap (f b)⟩ := by
  let out := if b then [2,4,1,3,3,4]++back else back
  have ender : Sends (clock b) (head++data b) out head := by
    cases b
    · exact nextPass
    · exact both
  have e := (emit f q v b).join ender
  have k := Fifo.Scale.closes (p:=4) (q:=3) (i:=clock b)
    (a:=encode f q v++(head++data b)) (by rw [e.1];cases b <;> rfl)
  rw [e.2] at k
  rw [turns.add,turns.add,entry,k,releaseRun]

theorem dispatch (f : Bool → α → Tape) (q : Bool → Digit) (v : List α) (b : Bool) :
    let z := launch (encode f q v) b
    read z (stamp z (if b then 15 else 9))=⟨q b,v.flatMap (f b)⟩ := by
  dsimp only
  rw [Fifo.exact,show (if b then 15 else 9)=1+(clock b).length+2 by cases b <;> rfl,
    rewrite]

theorem drain (f : Bool → α → Tape) (q : Bool → Digit) (v : List α) (b : Bool) :
    (∃t,line source (launch (encode f q v) b) t=[]) ↔ drains ⟨q b,v.flatMap (f b)⟩ := by
  rw [Fifo.halt,Depth.drop _ (1+(clock b).length+2),rewrite]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Twice
