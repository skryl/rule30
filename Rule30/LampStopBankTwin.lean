import Rule30.LampStopBankBroadcast
import Rule30.DoubleRelayBobbinTrackTwinLaw

/-!
Specialize the two-strip bank to a decrement of Twin, the
two-counter controller. Tokens toggle the low register exactly on
the selected axis. The intervening separator copies that register
into the initially empty high register. The command at the head
will consult the high register even when the low one is changed.
-/
namespace Rule30.LampStop.Bank.TwinGate
open TrackSpool
open TrackSpool.Duo (Action advance)
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {Q : Type} (p : Program Q) {q : Q} {u v : Twin.Bank}

def action (d : Bool) (a : Twin.Token) : Action := ⟨Twin.hit d a,fun _ => false⟩
def copy : Action := ⟨false,id⟩
def tokens (d : Bool) (a : Twin.Bank) := a.map (action d)
def bit (d : Bool) (a : Twin.Bank) := Twin.odd (Twin.size d a)

def left (q : Q) (u v : Twin.Bank) :=
  first (Twin.controller p) (Twin.load q u v) ++ tokens (Twin.axis (p q)) u
def right (q : Q) (v : Twin.Bank) :=
  copy :: tokens (Twin.axis (p q)) v

theorem token (h : Twin.mode (p q)=.prefix) (a : Twin.Token) (b : Bool) :
    reply (Twin.controller p) (.cell b (.token q a))=action (Twin.axis (p q)) a := by
  simp [reply,action,Twin.controller,Twin.action,Twin.flag,Twin.out,h,
    Duo.event,Duo.carry,Track.mark,argument]

theorem report (h : Twin.mode (p q)=.prefix) (b : Bool) :
    reply (Twin.controller p) (.cell b (.seam q))=copy := by
  simp [reply,copy,Twin.controller,Twin.action,Twin.flag,Twin.out,h,
    Duo.event,Duo.carry,Track.mark,argument,id]
  rfl

theorem strip (h : Twin.mode (p q)=.prefix) (b : Bool) (v : Twin.Bank) :
    (mark b (v.map (.token q))).map (reply (Twin.controller p))=
      tokens (Twin.axis (p q)) v := by
  induction v generalizing b with
  | nil => rfl
  | cons a v ih =>
    rw [List.map_cons,markHead,List.map_cons,token p h,ih]
    rfl

theorem responseStrip (h : Twin.mode (p q)=.prefix) (b : Bool) :
    (mark b (Twin.load q u v)).map (reply (Twin.controller p))=
      tokens (Twin.axis (p q)) u ++ right p q v := by
  induction u generalizing b with
  | nil =>
    simp only [Twin.load,List.map_nil,List.nil_append,markHead,List.map_cons,report p h,strip p h]
    rfl
  | cons a u ih =>
    rw [Twin.load,List.map_cons,List.cons_append,markHead,List.map_cons,token p h,←Twin.load,ih]
    rfl

theorem split (h : Twin.mode (p q)=.prefix) :
    both (Twin.controller p) (Twin.load q u v)=left p q u v++right p q v := by
  rw [both,second,responseStrip p h,left,List.append_assoc]

theorem lengths (q : Q) (u v : Twin.Bank) :
    (left p q u v).length=(Twin.load q u v).length+u.length ∧
    (right p q v).length=(Twin.load q u v).length-u.length := by
  rw [left,List.length_append,firstSize]
  simp [tokens,right,Twin.load]
  omega

theorem through (d b k : Bool) (a : Twin.Bank) :
    scan ⟨b,k⟩ (tokens d a)=⟨b ^^ bit d a,k⟩ := by
  rw [bit,←Twin.parity]
  induction a generalizing b with
  | nil => rfl
  | cons t a ih =>
    rw [tokens,List.map_cons,scan,←tokens]
    simp only [advance,action,Bool.xor_false,ih]
    rfl

theorem requestStrip (e : Twin.size (Twin.axis (p q)) u=Twin.size (Twin.axis (p q)) v)
    (h : Twin.mode (p q)=.prefix) :
    scan zero (first (Twin.controller p) (Twin.load q u v))=zero := by
  have r := Twin.ready p q u v e
  rw [initial _ (Track.initial (w:=Twin.load q u v) r.1) r,Twin.loadedKind,h]
  rfl

theorem before (e : Twin.size (Twin.axis (p q)) u=Twin.size (Twin.axis (p q)) v)
    (h : Twin.mode (p q)=.prefix) :
    scan zero (left p q u v)=⟨bit (Twin.axis (p q)) u,false⟩ := by
  rw [left,join,requestStrip p e h,zero,through,Bool.false_xor]

theorem after (q : Q) (v : Twin.Bank) (b : Bool) :
    scan ⟨b,false⟩ (right p q v)=⟨b ^^ bit (Twin.axis (p q)) v,b⟩ := by
  simp only [right,scan,advance,copy,id,Bool.false_xor,Bool.xor_false,through]

theorem halts (i : Two.Instr Q) : Twin.mode i=.halt ↔ i=.halt := by
  cases i <;> simp [Twin.mode]

theorem verdict (h : Twin.mode (p q)=.prefix) (u v : Twin.Bank) (z : Quad.Q) :
    testHead (Twin.controller p) (Twin.load q u v) z=true ↔
      p (Twin.dest q z.hi (p q))=.halt := by
  cases u <;>
    simp [Twin.load,testHead,stop,nextHead,command,argument,Twin.controller,
      Twin.action,Twin.flag,Twin.out,h,halts]

end Rule30.LampStop.Bank.TwinGate
