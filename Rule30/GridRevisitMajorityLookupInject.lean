import Rule30.GridRevisitMajorityLookupRow
import Rule30.GridRevisitMajorityLookupContact

/-!
Delivery of the physically selected table bit to the following two instructions. The intervention can force the result of their OR and change the next increment's carry.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 230000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Edge

def tailOps (s : Tape) := Signed.load false true (Signed.load true true s)
def cut (p : List Op) (i : Nat) := Script.port (p.length+4*i+1)
def drift (p : List Op) (i : Nat) := 12*(3+14*(p.length+4*i+1)+i)
def raw (p : List Op) (m : Nat) (u d e : Input) := Script.raw (start p m) (input p u d e)

theorem shift (i : Nat) (a : Bool) (s : Tape) :
    fillTrace (stack i) (load true a (tailOps s)) =
      load true a (tailOps (fillTrace (stack i) s)) := by
  rw [(panel true a false).shift,tailOps,(Signed.panel false true false).shift,
      (Signed.panel true true false).shift]
  rfl

theorem enter (h : Safe p u 0) (d e : Input) (i : Nat) :
    ∃v, Valid (start p i) (input p u d e) v ∧ v/2=address p u := by
  cases i with
  | zero => exact ⟨_,by simpa [start,table] using source h d e,rfl⟩
  | succ j =>
    refine ⟨_,four (three (two (receives h d e j))),?_⟩
    unfold address number
    cases (d j || e j) <;> simp <;> omega

private theorem record_input (v : List Op) (a : Input) :
    Signed.stock (record++v) a Script.blank =
      load false (a 0) (load true (a 1)
        (Signed.load false (a 2) (Signed.load true (a 3) (Signed.stock v (fun i=>a (i+4)) Script.blank)))) := rfl

theorem reach (h : Safe p u 0) (d e : Input) (w : j<m) :
    let i:=address p u
    let n:=cut p j
    let y:=steps (raw p m u d e) (12*(3+14*(p.length+4*j+1)+i))
    Mark y n (wide (d j)) ∧ ∃s,drop y n=load true (e j) (tailOps s) := by
  obtain ⟨k,f,g⟩ := enter h d e j
  obtain ⟨v,t,_,_⟩ := tails p w
  have z : start p m=start p j++(record++v) := by simpa [fetch,record] using t
  unfold raw Script.raw
  rw [z,Script.join]
  obtain ⟨r,x⟩ := Logic.initRun (Signed.stock (start p j) (input p u d e)
    (Signed.stock (record++v) (fun i=>input p u d e (i+(start p j).length)) Script.blank))
  obtain ⟨l,y⟩ := execute (c:=3) (k:=0) (n:=72) (by decide) r f.1 x
  rw [Holds,f.2,show (2*(3+14*(start p j).length)+k)/2=
        3+14*(start p j).length+address p u by omega] at l
  let a := input p u d e
  have t0 : input p u d e (0+(start p j).length)=d j := by
    rw [(sizes p j).1,Nat.zero_add]
    unfold input
    rw [if_neg (by omega),if_pos (by omega),show (p.length+4*j-p.length)/4=j by omega]
  have t1 : input p u d e (1+(start p j).length)=e j := by
    rw [(sizes p j).1]
    unfold input
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),
      show (1+(p.length+4*j)-p.length)/4=j by omega]
  have t2 : input p u d e (2+(start p j).length)=true := by
    rw [(sizes p j).1]
    unfold input
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have t3 : input p u d e (3+(start p j).length)=true := by
    rw [(sizes p j).1]
    unfold input
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  let q := fun i=>a (i+(start p j).length)
  let s := Signed.stock v (fun i=>q (i+4)) Script.blank
  have out : drop (Logic.init (Signed.stock (start p j) a (Signed.stock (record++v) q Script.blank)))
      (72+246*(start p j).length)=
      load false (d j) (load true (e j) (tailOps s)) := by
    refine y.trans ?_
    rw [record_input,t0,t1,t2,t3]
    rfl
  obtain ⟨M,r⟩ := launch (by omega) l out
  rw [shift] at r
  dsimp only
  rw [show cut p j=72+246*(start p j).length+246 by unfold cut Script.port;rw [(sizes p j).1];omega,
      show 3+14*(p.length+4*j+1)+address p u=3+14*(start p j).length+address p u+14 by rw [(sizes p j).1];omega]
  exact ⟨M,fillTrace (stack (3+14*(start p j).length+address p u+14)) s,r⟩

end Edge
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
