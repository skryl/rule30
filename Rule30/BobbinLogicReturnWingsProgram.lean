import Rule30.BobbinLogicReturnWingsTap

/-! Finite right clock, arbitrary pair of input counts. The four
regenerated controllers supply all additions. The clock is consumed
after the requested number of periods and exposes both updated counts
to a Boolean table, whose answer occurs as an ordinary binary bit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Tap
open Drift (Sends)
open Action (act below rep)
open Cut.Sensor (Flags residue tag complete balance probe)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def request (k : Nat) := rep H k ++ up ++ [1]
def reply (k : Nat) := rep exit k ++ [2,2,1,3]

theorem sizes (k : Nat) : (request k).length=6*k+4 ∧ (reply k).length=6*k+4 := by
  rw [request,reply,List.length_append,List.length_append,List.length_append,
    (duration k).1,(duration k).2]
  exact ⟨rfl,rfl⟩

theorem echo (k : Nat) : 1::reply k=request k ++ [3] := by
  rw [reply,request,←List.cons_append,closes]
  simp only [List.append_assoc]
  rfl

def install (k : Nat) (z : Tape) := Drift.convert (request k) (reply k) z

theorem delivered (k m n : Nat) (z : Tape) :
    turns (board m n (install k z)) (6*k+4)=⟨3,fields (m+3*k+3) (n+3*k) ++ z⟩ := by
  have e : Sends (request k) (install k z) (reply k) z :=
    Drift.realizes _ _ _ ((sizes k).1.trans (sizes k).2.symm)
  have g := (load k m n).join e
  change Sends (request k) _ _ _ at g
  have h := Scale.closes (i:=request k) (p:=1) (q:=3)
    (a:=registers m n ++ install k z) (by rw [g.1,echo])
  rw [(sizes k).1,g.2] at h
  exact h

def desired (f : Flags) (a q : Digit) :=
  residue (f (firstDigit a q) (secondDigit a)) - tag a q - tailPhase a q
def setup (f : Flags) (a : Digit) := balance (desired f a)
def stage (f : Flags) := Cut.Sensor.program (setup f) ++ probe

theorem chosen (m n : Nat) (f : Flags) :
    ∃w k q,(turns ⟨3,fields m n ++ stage f⟩ 3).ones =
      w ++ [residue (f (phase m) (phase n)) + Cut.Sensor.boost k q] := by
  obtain ⟨a,q,b,c,g⟩ := decode m n
  have h : act (fields m n ++ Cut.Sensor.program (setup f)) (trace a q)=
      [a,q,tailPhase a q + complete (setup f a) q] := by
    rw [Action.append,g,Cut.Sensor.load]
  let z := tailPhase a q + complete (setup f a) q
  have t : 3::act probe [a,q,z]=trace a q ++ [(send z (Cut.Sensor.penultimate a q)).write] :=
    congrArg (List.cons 3) (List.cons.inj (Cut.Sensor.headProbe a q z)).2
  have r := Scale.joined h t
  rw [Cut.Sensor.tailProbe] at r
  have f0 : z+tag a q=residue (f (phase m) (phase n)) +
      Cut.Sensor.boost (2*Cut.Sensor.sum (desired f a)) q := by
    rw [show z=tailPhase a q + complete (setup f a) q from rfl,
      setup,Cut.Sensor.filled,balance,desired,←b,←c]
    exact (show ∀x y d z : Digit,x+(d-y-x+z)+y=d+z by decide) _ _ _ _
  have j := congrArg State.ones r
  change (turns ⟨3,fields m n ++ Cut.Sensor.program (setup f) ++ probe⟩ 3).ones =
      _ ++ (_ ++ [z+tag a q]) at j
  rw [List.append_assoc,←List.append_assoc _ _ [z+tag a q],f0] at j
  exact ⟨_,_,_,j⟩

def input (k m n : Nat) (f : Flags) : Word :=
  tape m n (install k (stage f))

theorem bit (k m n : Nat) (f : Flags) :
    let w := input k m n f
    (line source w (stamp w (6*k+8))).reverse[2]? =
      some (f (phase (m+3*k+3)) (phase (n+3*k))) := by
  dsimp only
  obtain ⟨v,i,j,g⟩ := chosen (m+3*k+3) (n+3*k) f
  rw [show 6*k+8=(6*k+4+3)+1 from rfl,stamp,produced,Fifo.exact,input,tape,
    Energy.install,turns.add _ (6*k+4) 3]
  have e := delivered k m n (stage f)
  unfold board at e
  rw [e,g,children,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.reverse_append,List.getElem?_append_left]
  · exact Cut.Sensor.third _ _ _
  · exact (show ∀v k q,2 < (Cut.Sensor.signal v k q).reverse.length by decide) _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Tap
