import Rule30.DoubleRelayBobbinWeaveQueue
import Rule30.CompassSirenRetryTime
import Rule30.CompassQueueLampMark

/-! For each live source command the moving Queue admits a raw sample
on the single installed orbit. The two input-record commands are
complementary. Precisely one of them appends its branch script. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.QueueRun
open Rotor.Front.Pair.Compass
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false

def panel (m : Machine) := Queue.panel (source m)
def Visit (m : Machine) (w : Word) (t u : Nat) := Siren.Visit (source m) (seed m w) t u
def moment (m : Machine) (t u : Nat) := u+(panel m).P*Queue.skip (3*t) false
def sample (m : Machine) (w : Word) (t u : Nat) :=
  run (seed m w) (moment m t u) ((panel m).tap (3*t+1)+↑(moment m t u))

def Reads (m : Machine) (w : Word) (t : Nat) (b : Bool) (out : Word) :=
  (∃u≥t,Visit m w t u) ∧ ∀u,Visit m w t u →
    sample m w t u=b ∧ ∃v,line (source m) (input w) t=b::v ∧
      line (source m) (input w) (t+1)=v++(if sample m w t u then out else [])

variable {m : Machine} {w : Word} {t u : Nat}

theorem row (v : Visit m w t u) :
    frame (seed m w) u=(panel m).deck (3*t) (line (source m) (input w) t) := by
  have h : (CTS.initial (source m) (input w)).phase=Queue.phase (source m) 0 := by
    apply Fin.ext
    simp [CTS.initial,Queue.phase]
  rw [Visit,seed,install,Queue.encoded] at v
  have g := (Siren.Retry.elapsed h v).1
  rw [Nat.zero_add] at g
  rw [seed,install,Queue.encoded]
  exact g

theorem sampled (v : Visit m w t u) :
    sample m w t u=true ↔ (line (source m) (input w) t).head?=some true := by
  change frame (seed m w) (u+(panel m).P*Queue.skip (3*t) false)
    ((panel m).tap (3*t+1))=true ↔ _
  rw [Ruler.add,row v,Queue.Panel.deck,←Queue.Panel.after,Queue.Panel.clock,Queue.Lamp.head]

theorem reading {i : Fin 8} {b : Bool} {r : Word}
    (g : config (source m) (input w) t=⟨i,b::r⟩) :
    Reads m w t b ((source m).rules i) := by
  have h : line (source m) (input w) t=b::r := congrArg CTS.Config.tape g
  obtain ⟨s,v⟩ := Siren.complete (m:=t) (Queue.ready (source m) (input w))
    (by change line (source m) (input w) t≠[];rw [h];simp)
  refine ⟨⟨s,(Siren.sound (Queue.ready _ _) v).1,v⟩,fun j a => ?_⟩
  have e : sample m w t j=b := by rw [Bool.eq_iff_iff,sampled a,h];simp
  refine ⟨e,r,h,?_⟩
  rw [e]
  change (iterateSource CTS.next (CTS.initial (source m) (input w)) (t+1)).tape=_
  rw [Code.plus,←config,g]
  cases b <;> simp [iterateSource,CTS.next]

theorem after_word {i : Fin 8} {b : Bool} {x y : Word}
    (g : config (source m) (input w) t=⟨i,x++b::y⟩) :
    Reads m w (t+x.length) b ((source m).rules (Code.shift (p:=source m) i x.length)) := by
  have z : config (source m) (input w) (t+x.length)=
      ⟨Code.shift i x.length,(b::y)++Code.emit (p:=source m) i x⟩ := by
    rw [config,Code.plus,←config,g]
    exact Code.passBy _ _ _
  exact reading z

theorem at_two {i : Fin 8} {b : Bool} {x y : Word}
    (g : config (source m) (input w) t=⟨i,x++(!b)::b::y⟩) :
    Reads m w (t+x.length) (!b) ((source m).rules (Code.shift (p:=source m) i x.length)) ∧
    Reads m w (t+x.length+1) b ((source m).rules (Code.shift (p:=source m) i (x.length+1))) := by
  have a := after_word g
  rw [show x++(!b)::b::y=(x++[!b])++b::y by rw [List.append_assoc];rfl] at g
  have z := after_word g
  rw [List.length_append,List.length_singleton,←Nat.add_assoc] at z
  exact ⟨a,z⟩

def AtLetter (m : Machine) (w : Word) (k j : Nat) (b : Bool) :=
  let p := (m.state (false,w) k).1
  let t := time m w k+8*j
  Reads m w t (!b) (middle (m.route p false)) ∧
  Reads m w (t+1) b (middle (m.route p true))

theorem input_visit {k : Nat} {x y : Word} {b : Bool}
    (e : (m.state (false,w) k).2=x++b::y) : AtLetter m w k x.length b := by
  let p := (m.state (false,w) k).1
  have g : config (source m) (input w) (time m w k)=
      ⟨slot p,input x++(!b)::b::(List.replicate 6 false++input y)⟩ := by
    rw [reached,start,e]
    simp only [input,List.flatMap_append,List.flatMap_cons]
    cases b <;> rfl
  have a := at_two g
  rw [length,←Code.add,show Code.shift (p:=source m) (slot p) (8*x.length)=slot p from
    fixed m.compile p x.length] at a
  have d : (source m).rules (slot p)=middle (m.route p false) ∧
      (source m).rules (Code.shift (p:=source m) (slot p) 1)=middle (m.route p true) := by
    cases p <;> exact ⟨rfl,rfl⟩
  rw [d.1,d.2] at a
  exact a

end Rule30.DoubleRelay.Bobbin.Weave.QueueRun
