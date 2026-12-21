import Rule30.BobbinRelayRailTwinQuartetPortEnter
import Rule30.BobbinRelayRailTwinStageRenew

/-!
Two data inputs. The first occupies the single cell at site −2.
The second selects a fixed-size raw pattern. Neither input changes
the location or the phase of the first programmable record.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

namespace Port

variable {x s : Tape} {n i : Nat} {a : Bool}

theorem start (h : Primed x n pulse (15*i) (Turn.lead a)) (d : drop x n=enter.slot s) :
    AtLabel (steps x 48) (n+81) i (first a) ∧ drop (steps x 48) (n+81)=s := by
  have p : enter.Sends 0 [Turn.lead a] 10 (marks (first a)) := by
    cases a
    · exact EnterLow.verified
    exact EnterHigh.verified
  exact Card.transfer (i:=i) p enterClock ⟨_,List.mem_singleton_self _,h⟩ d

def seed (a b : Bool) (s : Tape) :=
  Rec.concat (fun j => if j=2 then a else false) 3
    (Renew.adapter .keep (enter.slot (load (selector b) s)))

theorem launch (a b : Bool) (s : Tape) :
    AtLabel (steps (seed a b s) 891) 1223 0 (input a b) ∧
    drop (steps (seed a b s) 891) 1223=s := by
  have d : drop (seed a b s) (2+1)=Renew.adapter .keep (enter.slot (load (selector b) s)) :=
    Rec.tail ..
  obtain ⟨h,v⟩ := Renew.release (by decide) d
  change Primed _ 22 pulse 0 (Turn.lead a) at h
  obtain ⟨e,w⟩ := start (i:=0) h v
  rw [show 891=4+48+839 by rfl,steps_add,steps_add _ 4]
  exact selectAt b e w

theorem run (a b : Bool) (u v : List Op) (s : Tape) :
    let x := seed a b (load (u++v) s)
    AtLabel (steps x (891+ticks u)) (1223+span u) (raise u (input a b)) (label u (input a b)) ∧
    drop (steps x (891+ticks u)) (1223+span u)=load v s := by
  obtain ⟨h,d⟩ := launch a b (load (u++v) s)
  have e := visit u v h d
  rw [Nat.zero_add,←steps_add] at e
  exact e

end Port

namespace Stream

def put (g : Card) (f : Program) : Program
  | 0 => g
  | j+1 => f j

def prepend : List Op → Program → Program
  | [],f => f
  | g::u,f => put g.card (prepend u f)

theorem put_tail (g : Card) (f : Program) (r : Nat) : deck (put g f) 1 r=deck f 0 r := by
  apply same
  intro m
  rw [Nat.add_comm 1 m,Nat.zero_add]
  rfl

theorem put_slot (g : Card) (f : Program) : deck (put g f) 0 0=g.slot (deck f 0 0) := by
  rw [prepared,put_tail]
  rfl

theorem put_after (g : Card) (f : Program) (r : Nat) :
    drop (deck (put g f) 0 r) g.span=deck f 0 ((g.time+r)%15) := by
  have e := after (put g f) 0 r
  rw [show 0+1=1 by rfl,put_tail] at e
  exact e

theorem preload (u : List Op) (f : Program) : deck (prepend u f) 0 0=load u (deck f 0 0) := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    rw [prepend,put_slot,ih]
    rfl

theorem pre_after (u : List Op) (f : Program) (r : Nat) (l : r<15) :
    drop (deck (prepend u f) 0 r) (span u)=deck f 0 ((ticks u+r)%15) := by
  induction u generalizing r with
  | nil =>
    rw [prepend,span,ticks,Nat.zero_add,Nat.mod_eq_of_lt l]
    funext i
    rw [drop,Nat.zero_add]
  | cons g u ih =>
    rw [span,Rec.split,prepend,show g.span=g.card.span by rfl,put_after,ih _ (by omega),ticks]
    change deck f 0 ((ticks u+(g.time+r)%15)%15)=_
    rw [show (ticks u+(g.time+r)%15)%15=(g.time+ticks u+r)%15 by omega]

def start (f : Program) (a b : Bool) := Port.seed a b (deck f 0 0)

theorem initial (f : Program) (a b : Bool) : drop (start f a b) 1223=deck f 0 6 := by
  have l := (select a b).1
  have t := (select a b).2.1
  rw [start,Port.seed,show 1223=3+(19+(81+1120)) by rfl,Rec.split,Rec.tail,
    Renew.adapter,Rec.split,Rec.tail,←preload,←put_slot,phase _ _ _ (by decide)]
  rw [Rec.split]
  change drop (drop (deck (put Port.enter (prepend (selector b) f)) 0 4) Port.enter.span) 1120=_
  rw [put_after,←l,pre_after _ _ _ (by omega),t]
  rfl

end Stream
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
