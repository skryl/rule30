import Rule30.TrackSpoolSpindlePortalShadeJunctionPadPass

/-!
One instruction sums a fresh input block with the incoming counter,
classifies zero, one, or more, then writes the selected Boolean answer
as the new count. The low marker and the same prepared input interface
are restored on the original orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Junction
variable {x s : Tape} {n i j k : Nat} {a b c : Bool}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
namespace Pad
variable {t r m : Nat} {v : List Op} {w : List Bool}
open Binary.Field (script late)
variable {f : Query}

def transfer (f : Query) (s : Tape) :=
  install f (Restart.room false (Race.Guard.load false s))

theorem branch (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=transfer f s) :
    Restart.At (steps x 737) (n+1064) ((f (three i)).toNat,false) s := by
  obtain ⟨z,g,r⟩ := count l h d
  have p := Race.Guard.execute (by omega) g r
  rw [show 737=602+135 by decide,steps_add]
  have u : (false != f (three i))=f (three i) := by cases f (three i) <;> rfl
  rw [u] at p
  exact ⟨by omega,p⟩

def entered (t m : Nat) := t+495*m
def boundary (t m : Nat) := entered t m+737
def endAt (t m : Nat) := out (boundary t m)
def port (n m : Nat) := n+713*m
def address (n t m : Nat) := port n m+1064+span (boundary t m)
def total (i : Nat) (w : List Bool) := i+Binary.Field.tally w false
def result (i : Nat) (w : List Bool) (f : Query) := (f (three (total i w))).toNat
def stage (t : Nat) (w : List Bool) (f : Query) (s : Tape) :=
  Restart.load (script w) (transfer f (stock (boundary t w.length) s))

structure Ready (x : Tape) (t n i : Nat) (s : Tape) : Prop where
  live : Restart.At (steps x t) n (i,false) s
  raw : drop x n=Repeat.unscan (period t) s

theorem charge (h : Restart.At x n (i,false) (Restart.load (script w) s)) :
    Restart.At (steps x (495*w.length)) (port n w.length) (total i w,false) s := by
  obtain ⟨l,e,q,g⟩ := Binary.Field.run w false i
  have z := Restart.execute h l
  rw [e,q,g] at z
  exact z

theorem ready (h : Ready x t n i (stage t w f s)) :
    Restart.At (steps x (entered t w.length)) (port n w.length)
      (total i w,false) (transfer f (stock (boundary t w.length) s)) := by
  rw [entered,steps_add]
  exact charge (w:=w) h.live

theorem pad (h : Ready x t n i (stage t w f s)) :
    Restart.At (steps x (boundary t w.length)) (port n w.length+1064)
      (result i w f,false) (stock (boundary t w.length) s) := by
  obtain ⟨p,q,r⟩ := ready h
  rw [boundary,steps_add]
  exact branch p q r

theorem cycle (h : Ready x t n i (stage t w f s)) :
    Ready x (endAt t w.length) (address n t w.length) (result i w f) s :=
  ⟨run (pad h),suffix (pad h).2.2⟩

theorem internal (h : Ready x t n i (stage t w f s)) :
    let p := port n w.length
    let j := entered t w.length
    state (push (steps x (j+97))) (p+128)=three (total i w) ∧
    steps x (j+103) (p+136)=bit (choose f) (three (total i w)) ∧
    steps x (j+603) (p+869)=(!f (three (total i w))) := by
  obtain ⟨l,q,d⟩ := ready h
  obtain ⟨a,b,_⟩ := returning l q d
  obtain ⟨_,g,w⟩ := count l q d
  have z := (Race.Guard.contact g w).1
  dsimp only
  rw [steps_add _ _ 97,steps_add _ _ 103,steps_add _ _ 603]
  refine ⟨a,b,?_⟩
  rw [show 603=602+1 by decide,steps_add _ _ 1,z]
  exact (by decide : ∀d : Bool,((false != d).toNat==0)=(!d)) _

end Pad
end Junction
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
