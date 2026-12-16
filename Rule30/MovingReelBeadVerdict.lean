import Rule30.MovingReelBeadCommand

/-!
The initial records, the generated selector commands, the newly
emitted 3 or 4 and its later consumption all refer to ordinary
Bobbin, with no clock in the cyclic tag rule.
-/
namespace Rule30.MovingReel.Bead
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (tree lift digits decode stops)
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select (spin)

theorem route (i j : Nat) (b : Bool) :
    drains (current i j b) ↔ j≤i ∧ spin b j=false := by
  by_cases a : j≤i
  · have p := iter (i-j+1) 0 j b
    rw [show i-j+1+j=i+1 by omega,Nat.zero_add] at p
    rw [current,Depth.drop _ j,p,←current,terminal,and_iff_right a]
  have t := iter 0 (j-(i+1)) (i+1) b
  rw [Nat.zero_add,Nat.sub_add_cancel (by omega)] at t
  rw [current,Depth.drop _ (i+1),t]
  refine iff_of_false ?_ (fun e=>a e.1)
  cases j-(i+1) with
  | zero => exact tie _
  | succ n => exact passedOver n _

theorem verdict (i j : Nat) (b : Bool) :
    stops (input i j b) ↔ j≤i ∧ spin b j=false := by
  rw [Depth.stops,halt,Depth.drop _ 2,install,route]

def before (i j : Nat) := digits (tree (i+1))++digits (lead j)
def after (i j : Nat) := digits (cap j)++(send 0 (before i j)).ones
def phaseAt (j : Nat) : Digit := if j=0 then 2 else 0
def beginAt (i j : Nat) (b : Bool) (n : Nat) := stamp (input i j b) (2+n)

theorem selected {i j n : Nat} (a : n≤i) (g : n≤j) (b : Bool) :
    At (input i j b) (beginAt i j b n) (datum (spin b n))
      (phaseAt (j-n)) (after (i-n) (j-n)) := by
  have w (u v : Nat) : (send 0 (before u v)).write=phaseAt v := by
    change (send 0 (digits (lift (tree u))++digits (lead v))).write=_
    rw [send.append,(decode _).1]
    cases v with
    | zero => rfl
    | succ v =>
      change (send 0 (digits (lift (lead v)))).write=_
      rw [(decode _).1];rfl
  rw [←w (i-n) (j-n),after]
  apply command
  have e := reached a g b
  rw [current,sectionAt,part,←List.append_assoc,←before] at e
  exact e

theorem rewrite (b : Bool) : put 0 (datum b)=[datum (!b)] := by cases b <;> rfl

theorem emitted {i j : Nat} (h : j≤i) (b : Bool) :
    queue i j b (j+1)=residue (i-j) (spin b j) := by
  have e := reached h (Nat.le_refl j) b
  rw [Nat.sub_self] at e
  rw [queue,ForwardLoom.Bobbin.Fifo.exact] at e ⊢
  rw [←Nat.add_assoc,turns,e,finalPass]

def beforeRead (i : Nat) := digits (tree i)++[3,3,3,3]

theorem reread {i j : Nat} (h : j≤i) (b : Bool) :
    let s := send 0 (beforeRead (i-j))
    At (input i j b) (beginAt i j b (j+1)) (endDigit (spin b j)) s.write s.ones := by
  dsimp only
  have e := emitted h b
  rw [residue,show ∀(i : Nat) (d : Digit),
    digits (tree i)++[3,3,3,3,d]=beforeRead i++d::[] by
      intro k d;rw [beforeRead,List.append_assoc];rfl] at e
  exact command (x:=beforeRead (i-j)) (z:=[]) e

theorem dischargedAt {i j : Nat} (h : j≤i) (b : Bool) (l : spin b j=false) :
    queue i j b (i+2)=⟨4,[]⟩ := by
  have p := emitted h b
  rw [queue,ForwardLoom.Bobbin.Fifo.exact,l] at p
  rw [queue,ForwardLoom.Bobbin.Fifo.exact,
    show 2+(i+2)=2+(j+1)+(i-j+1) by omega,turns.add,p,ending]

end Rule30.MovingReel.Bead
