import Rule30.TrackSpoolSpindlePortalShadeJunction

/-!
The last nine sites of the classifier select one of four predicates
without changing the western trit history. A following adapter can
optionally complement the predicate. This implements all eight
binary tables on the count classes zero, one, and at least two.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Junction
variable {x s : Tape} {n i j k : Nat} {a b c : Bool}

abbrev Query := Carry → Bool
def invert (f : Query) := (f hot && f cold) || (f hot && f warm) || (f cold && f warm)
def choose (f : Query) : Fin 4 :=
  if f hot != invert f then 1 else if f cold != invert f then 2
  else if f warm != invert f then 3 else 0
def mode (f : Query) := if invert f then Renew.Op.flip else Renew.Op.keep

def word (u : Fin 4) := 181+u.val
def bit (u : Fin 4) : Carry → Bool
  | hot => decide (u=1)
  | cold => decide (u=2)
  | warm => decide (u=3)

theorem table (f : Query) (q : Carry) : (mode f).eval (bit (choose f) q)=f q := by
  cases q <;> unfold mode choose invert <;>
    cases f hot <;> cases f warm <;> cases f cold <;> rfl

def endWord := digits "121222"
def select (u : Fin 4) (s : Tape) :=
  Rec.concat (word u).testBit 9 (Repeat.unscan endWord.reverse s)

theorem check (u : Fin 4) (i : Nat) :
    examine 7 (word u) [] (tag i) endWord=true ∧
    (Repeat.manyBits (tag i).reverse (word u)).testBit 8=bit u (three i) := by
  match i with
  | 0 => revert u;decide +kernel
  | 1 => revert u;decide +kernel
  | _+2 =>
    change _ ∧ (Repeat.manyBits (tag 2).reverse (word u)).testBit 8=bit u (three 2)
    change examine 7 (word u) [] (tag 2) endWord=true ∧ _
    revert u;decide +kernel

theorem selected (l : 2≤n) (h : Future x n (tag i)) {u : Fin 4}
    (d : drop x n=select u s) :
    steps x 6 (n+8)=bit u (three i) ∧ drop (steps x 6) (n+9)=s := by
  obtain ⟨w,t⟩ := Stage.unpack d
  have e : examine 7 (word u) (trace x n 4) (tag i) endWord=true := by
    rw [←(check u i).1]
    match i with
    | 0 | 1 | _+2 => rfl
  have z : trace (steps x 6) (n+9) 6=endWord.reverse := examine_ok l w rfl h e
  have g : trace (steps x 6) n 6=(tag i).reverse := by
    have a : (tag i).length=6 := by match i with | 0 | 1 | _+2 => rfl
    rwa [Future,a] at h
  refine ⟨?_,by rw [Repeat.before,z,t,Repeat.packed]⟩
  change drop (steps x 6) n 8=_
  rw [Repeat.before,g,fillLocalMany (x:=drop x n) (y:=(word u).testBit) w _ _ (by decide),
    Repeat.many_ok,(check u i).2]

def probe (u : Fin 4) (s : Tape) := feed (select u s)

theorem present (l : 2≤n) (h : Future x n (signal i (phase false i))) {u : Fin 4}
    (d : drop x n=probe u s) :
    steps x 43 (n+47)=bit u (three i) ∧ drop (steps x 43) (n+48)=s := by
  obtain ⟨w,t⟩ := presents l h d
  rw [show 43=37+6 by decide,steps_add]
  exact selected (by omega) w t

end Junction
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
