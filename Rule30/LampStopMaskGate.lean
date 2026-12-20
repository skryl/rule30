import Rule30.LampStopMaskStream
/-!
The raw mark in the leading X slot is also an input to the
classifier. A one-cell intervention on a comparison path restores
the alternate trit and every unread command. This does not rewrite
the earlier tail observations.
-/
namespace Rule30.LampStop.Mask
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live patch patchAfter patchShift shift patchOnly patchAlarm)
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 730

def change (x : Row) (m : Nat) := patch x 137 (origin m-55) 216
def offset (K : Nat → Bool) (n i : Nat) := K (n+i)
def tick (P : Word) (i : Nat) := startAt P i+137
def site (l : Nat) := origin (remaining (l+1))-55
def altered (x : Row) (P : Word) (i l : Nat) := patch x (tick P i) (site l)

variable {x : Row} {b p k : Bool} {u : Commands}

theorem rejoin (h : Live x (stateBit p) (data b::0::u)) :
    Live (change x (u.length+2)) (trit.act (data (!b)) (stateBit p)) (0::u) := by
  have q := switched (present h)
  rw [show origin (u.length+2)-652+597=origin (u.length+2)-55 by omega,
      show origin (u.length+2)-652+216=origin (u.length+1)-326 by unfold origin;omega] at q
  have d : Has (change x (u.length+2)) (origin (u.length+1)-326) (326+16)
      (Plan.Packed.join 1 326 (trit.command 0) (trit.state (trit.act (data (!b)) (stateBit p)))) := by
    rw [change,patch,if_neg (by decide)]
    exact q
  obtain ⟨v,a⟩ := d.split
  have r := Live.skip (u:=[data b]) (v:=0::u) h
  have g : Has (run x 216) (origin (u.length+1)-326) 326 (trit.command 0) :=
    packet (u:=[]) (v:=u) r
  apply Plate.Pilot.recover r
  · rw [show origin (u.length+1)-326+↑(326:Nat)=origin (u.length+1) by omega] at a
    exact a
  intro i l
  rw [List.length_cons] at l
  by_cases e : i<origin (u.length+1)-326
  · rw [change,patch,if_neg (by decide),Shuttle.Switch.unchanged _ _ _ _
      (by unfold origin at *;omega),←run_add]
    rfl
  let n := (i-(origin (u.length+1)-326)).toNat
  have m : n<326 := by unfold n;omega
  have eq := (v n m).symm.trans (g n m)
  rw [show origin (u.length+1)-326+↑n=i by unfold n;omega] at eq
  exact eq

theorem alternate (h : Live x (stateBit p) (block k b++u)) :
    Live (change x (6+u.length)) (trit.act (data (!b)) (stateBit p)) (judge k++u) := by
  have eq : judge k=0::(judge k).tail := by cases k <;> rfl
  rw [block,List.cons_append,eq,List.cons_append] at h
  have r := rejoin h
  have e : ((judge k).tail++u).length+2=6+u.length := by
    rw [List.length_append,show (judge k).tail.length=4 by cases k <;> rfl];omega
  rw [e] at r
  rw [eq,List.cons_append]
  exact r

theorem append (K : Nat → Bool) (a w : Word) :
    program K (a++w)=program K a++program (offset K a.length) w := by
  induction a generalizing K with
  | nil => rw [List.nil_append,program,List.nil_append,show offset K [].length=K by
      funext i;simp [offset]]
  | cons b a ih =>
    rw [List.cons_append,program,ih,program,List.append_assoc,
      show offset (tail K) a.length=offset K (b::a).length by
        funext i;unfold offset tail;rw [List.length_cons];congr 1;omega]

theorem entryAt (P a w : Word) (K : Nat → Bool) (positive b : Bool) :
    let y := (code P K positive).row (a++b::w)
    let J := offset K a.length
    Live (run y (startAt P a.length)) (stateBit (scan K false a))
      (block (J 0) b++(program (tail J) w++finish positive)) := by
  have e := loaded P (a++b::w) K positive
  rw [append,List.append_assoc (program K a),program,
    List.append_assoc (block _ _)] at e
  exact enter e (length K a) (acts K false a)

theorem marker (P a w : Word) (K : Nat → Bool) (positive b : Bool) :
    let x := (code P K positive).row (a++b::w)
    let t := tick P a.length
    let j := site w.length
    run x t j=b ∧ ∀ i,altered x P a.length w.length t i≠run x t i ↔ i=j := by
  have e := (leadAt (entryAt P a w K positive b) false).1
  rw [←run_add] at e
  exact ⟨e,patchOnly _ _ _⟩

theorem after (P a w : Word) (K : Nat → Bool) (positive b : Bool) :
    let y := (code P K positive).row (a++b::w)
    let J := offset K a.length
    Live (altered y P a.length w.length (startAt P a.length+216))
      (trit.act (data (!b)) (stateBit (scan K false a)))
      (judge (J 0)++(program (tail J) w++finish positive)) := by
  have e := alternate (entryAt P a w K positive b)
  rw [List.length_append,length,endSize,
    show 6+(6*w.length+4)=remaining (w.length+1) by unfold remaining;omega] at e
  have q := congrFun (patchShift ((code P K positive).row (a++b::w)) 137
    (site w.length) (startAt P a.length)) 216
  rw [shift] at q
  dsimp only [altered,tick]
  rw [q]
  exact e

end Rule30.LampStop.Mask
