import Rule30.PentaTollSwiftChannel
import Rule30.PentaTollSwiftStorage
import Rule30.PentaTollSwiftIdle
import Rule30.PentaTollSwiftNine

/-! If a frame starts with a cold station, it is a new installation
of the same machine. Advancing j slots changes the return offset
to D+8j. No external resetting operation is allowed. -/
namespace Rule30.Penta.Toll.Swift.Nine
open Triad (Token beginAt)
set_option Elab.async false
variable {Q : Type} {c : Code (Token Q)} {u : Sender Q} {x : Row}

theorem shiftedRecord {α : Type} {a a' : Nat → α} {v v' : Nat → Bool} (j : Nat)
    (ha : ∀i,a' i=a (j+i)) (hv : ∀i,v' i=v (j+i)) (m : Nat) :
    Eye.record a' v' 0 m=Eye.record a v j m := by
  have s (i n : Nat) :
      Pitch.slide (Eye.names a' v') i n=Pitch.slide (Eye.names a v) (j+i) n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [Pitch.slide,Pitch.slide,Eye.names,Eye.names,ha,hv,ih,Nat.add_assoc]
  rw [Eye.record,Eye.record,s 0,Nat.add_zero]

theorem sceneVoice (x : Row) (j i : Nat) : voice (scene x j) i=voice x (3*j+i) := by
  rw [voice,voice,scene,←run_add,show (3*j+i)/3=j+i/3 by omega,
    show (3*j+i)%3=i%3 by omega,Nat.mul_add,Nat.add_assoc]

theorem cold {p : Program} {d j : Nat} (r : Repeats p d) (e : Fits x p)
    (a : ∃i,j=d*i) (q : carry p (receive p x) j=false) (b : receive p x j=false) :
    Fits (scene x j) p := by
  obtain ⟨i,rfl⟩ := a
  have h := e.live (d*i)
  have t := r.tape 0 i
  rw [Nat.zero_add] at t
  rw [Ready,pair,t,q,b] at h
  exact h

def restart (u : Sender Q) (s : Two.Config Q) : Sender Q := {u with s:=s}

variable {p : Program} {d j : Nat}

theorem shiftedReceive (r : Repeats p d) (a : ∃i,j=d*i) (b : receive p x j=false) :
    receive p (scene x j)=fun i => receive p x (j+i) := by
  obtain ⟨l,rfl⟩ := a
  funext i
  cases i with
  | zero => rw [Nat.add_zero,b];simp [receive,contacts]
  | succ i =>
    exact Idle.Near.read r (n:=length*(i+1)+8) (fun _ _ => rfl) (by omega) (Nat.le_refl _)

theorem shiftedInput {α : Type} {f : Code α} (r : Repeats p f.period)
    (a : ∃i,j=f.period*i) (b : receive p x j=false) (m : Nat) :
    Eye.record f.address (receive p (scene x j)) 0 m=Eye.record f.address (receive p x) j m := by
  rw [shiftedReceive r a b]
  apply shiftedRecord j _ (fun _ => rfl)
  intro i
  obtain ⟨l,g⟩ := a
  rw [Nat.add_comm j,g,f.sameAddress]

structure Format (c : Code (Token Q)) (u : Sender Q) : Prop where
  periodic : Repeats u.program c.period
  naming : u.label=c.address
  taps : u.output=c.target

structure Mounted (c : Code (Token Q)) (u : Sender Q) (x : Row) (d : Nat) : Prop
    extends Format c u where
  ready : Fits x u.program
  channel : c.Channel (receive u.program x) (voice x) d

theorem Format.start (a : Format c u) (e : Fits x u.program)
    (l : c.Line (beginAt u.s) (receive u.program x) (voice x)) :
    let n := c.period*(beginAt u.s).length
    let m := c.period+8*n
    let y := scene x n
    Mounted c u y m ∧ Eye.record c.address (receive u.program y) 0 m=beginAt u.s := by
  let n := c.period*(beginAt u.s).length
  let w := receive u.program x
  have active := admittedHigh e
  have b : w n=false := l.blank active n (Nat.le_refl _)
  have zero : carry u.program w n=false := by
    have h := unchanged u.program w 0 n (fun i h => l.blank active _ (by unfold n at h;omega))
    rw [Nat.zero_add,carry] at h
    exact h
  have g : ∃i,n=c.period*i := ⟨_,rfl⟩
  refine ⟨⟨a,cold a.periodic e g zero b,?_⟩,?_⟩
  · rw [shiftedReceive a.periodic g b,show voice (scene x n)=(fun k => voice x (3*n+k))
        from funext (sceneVoice _ _)]
    exact l.channel active
  rw [shiftedInput a.periodic g b]
  have f := l.head active
  have empty : Eye.record c.address w 0 n=[] :=
    Code.blank _ _ _ _ (fun i h => l.blank active _ (by unfold n at h;omega))
  rw [show c.period+3*(3*(c.period*(beginAt u.s).length))=n+(c.period+8*n)
      by unfold n;omega,Eye.merge,Nat.zero_add,empty,List.nil_append] at f
  exact f

namespace Mounted
variable (h : Mounted c u x d)
include h

theorem shift (a : ∃i,j=c.period*i) (q : carry u.program (receive u.program x) j=false)
    (b : receive u.program x j=false) : Mounted c u (scene x j) (d+8*j) := by
  refine ⟨h.toFormat,cold h.periodic h.ready a q b,?_⟩
  rw [shiftedReceive h.periodic a b,show voice (scene x j)=(fun k => voice x (3*j+k))
      from funext (sceneVoice _ _)]
  exact h.channel.shift a

theorem order {s : Two.Config Q}
    (a : Eye.record c.address (receive u.program x) 0 d=beginAt s) :
    ((restart u s).flow x).Ordered := by
  intro k
  refine ⟨d+3*k,?_⟩
  change Eye.record u.label (receive u.program x) 0 (d+3*k)=
    beginAt s ++ Eye.record u.output (voice x) 0 k
  have f := h.channel.transcript 0 k
  rw [Nat.mul_zero,Nat.add_zero] at f
  rw [h.naming,h.taps,Eye.merge,Nat.zero_add,a,f]

end Mounted
end Rule30.Penta.Toll.Swift.Nine
