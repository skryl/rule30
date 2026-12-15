import Rule30.DoubleTapeQuadArithmetic

/-!
A physical one-site test in a byte whose first two debits leave zero.
Every write remains live, including on high bytes that receive a
third borrow through the four-state station.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic.Alter
open Two.Feedback
open Five.Triple (Kind Stage turns cost final serial)
open Five.Triple.Edit (age pos hole flip endRow)
open Five.Guarded (after after_after)
open Recurrent (frame translate toggle)
open Three.Loop (rim rim_cost rim_back)
set_option Elab.async false

def stage (low : Bool) : Stage := if low then 0 else 2
def kind (low : Bool) : Kind := if low then .initial else .high
def need (low : Bool) : State := if low then 3 else 2
def phase (low : Bool) (j : Nat) := turns (stage low) j+1
def date (low : Bool) (j : Nat) (i : Stage) := 325+13*phase low j+Five.Triple.Edit.age i
def displacement (low : Bool) (j : Nat) : Int := 152+6*↑(phase low j)
def site (low : Bool) (j : Nat) (i : Stage) := pos i-displacement low j
def changed (x : Row) (low : Bool) (j : Nat) (i : Stage) :=
  toggle (run x (date low j i)) (site low j i)
def ticks (low : Bool) := 325+13*turns (stage low) 8
def cells (low : Bool) := 477+19*turns (stage low) 8

theorem one (x : Row) (low : Bool) (j : Nat) (i : Stage) (a : Int) :
    changed x low j i a≠run x (date low j i) a ↔ a=site low j i := Recurrent.toggle_one _ _ _

theorem bounds (low : Bool) (j : Nat) (i : Stage) (lt : j<8) :
    date low j i≤ticks low ∧ ticks low≤1235 ∧ ticks low≤cells low := by
  have e : ∀ (h : Bool) (k : Fin 8) (r : Stage),
      date h k.val r≤ticks h ∧ ticks h≤1235 ∧ ticks h≤cells h := by decide +kernel
  exact e low ⟨j,lt⟩ i

theorem shifted (x : Row) (low : Bool) (j : Nat) (i : Stage) :
    flip (frame (Byte.issued x) (turns (stage low) j)) i=
      fun a => changed x low j i (a-displacement low j) := by
  have v (a : Int) :
      hole (frame (Byte.issued x) (turns (stage low) j)) i a=
      run x (date low j i) (a-displacement low j) := by
    rw [Five.Triple.Edit.hole,←Recurrent.frame_add,Byte.issued,port,Three.Cards.port,
      ←Recurrent.frame_add,←Recurrent.frame_add]
    unfold Recurrent.frame
    rw [translate,←run_add,
      show shift x (-2)=(fun b => x (b-2)) from rfl,translate]
    congr 1 <;> simp only [date,displacement,phase] <;> omega
  funext a
  simp only [Five.Triple.Edit.flip,changed,toggle,site,v,
    show (a-displacement low j=pos i-displacement low j)=(a=pos i) by apply propext;omega]

theorem moved (x : Row) (low : Bool) (j : Nat) (i : Stage) (lt : j<8) :
    endRow (Byte.issued x) (stage low) 8 j i=
      Five.Guarded.after (changed x low j i) (ticks low-date low j i) (cells low-date low j i) := by
  have h := bounds low j i lt
  have a := Five.Triple.Edit.suffix_time (stage low) j 1
  have b := Five.Triple.Edit.suffix_time (stage low) (j+1) (8-(j+1))
  rw [show j+1+(8-(j+1))=8 by omega] at b
  have s : turns (stage low) (j+1)=turns (stage low) j+cost (final (stage low) j) := by
    rw [a.1]
    simp only [turns,Nat.add_zero]
  have c : 2≤cost (final (stage low) j) := (by decide : ∀ r : Stage, 2≤cost r) _
  have d : Five.Triple.Edit.age i≤4 := by unfold Five.Triple.Edit.age;omega
  funext u
  rw [Five.Triple.Edit.endRow,Five.Triple.Edit.moved,shifted,frame,translate,
    ←run_add,translate,Five.Guarded.after,shift,Ruler.frame]
  congr 1 <;> unfold displacement ticks cells date phase at * <;> omega

variable {x y : Row} {low : Bool} {u : Byte} {v w : List Bool} {b : Bool}

theorem loaded (a : Down x ((u.loop (kind low)).make y)) (m : Mode x (need low)) :
    (serial (stage low) u.bits).Live (Byte.issued x)
      (Control.Dense.load (rim (Byte.pad (kind low))).tape ((u.loop (kind low)).tail y))
      (Five.Triple.Edit.entryState (stage low)) := by
  cases low <;> exact Byte.loaded (u:=u) (p:=kind _) a m

theorem select (s : Five.State) (h : Five.Triple.Edit.Off 2 s) :
    Five.Triple.Four.returned s=0 ∨ Five.Triple.Four.returned s=3 := by
  decide +revert +kernel

theorem timing (low : Bool) :
    ticks low+13*Byte.pad (kind low)=1235 ∧ cells low+19*Byte.pad (kind low)=1807 :=
  by decide +revert +kernel

theorem reroute (a : Down x ((u.loop (kind low)).make y)) (m : Mode x (need low))
    (e : Five.PairLatch.value u.bits=Five.Triple.Edit.expected (stage low))
    (eq : u.bits=v++b::w) (i : Stage) :
    let t := date low v.length i
    let z := run (changed x low v.length i) (9170-t)
    Down z y ∧ (Mode z 0 ∨ Mode z 3) := by
  have lt : v.length<8 := by
    have n := u.width
    rw [eq,List.length_append,List.length_cons] at n
    omega
  obtain ⟨s,h,c⟩ := Five.Triple.Edit.edited (loaded (u:=u) (low:=low) a m) e eq i
  have f : final (stage low) 8=2 := (by decide : ∀ b : Bool, final (stage b) 8=2) _
  rw [u.width,f] at c
  rw [u.width,moved x low _ i lt] at h
  let k := Byte.pad (kind low)
  have z := (rim k).run h
  let L := u.loop (kind low)
  have r := Loop.absorb (p:=L) z
  dsimp only at r
  have g : (rim k).tape.length=k := rim_cost _
  have j : L.drift=675 := by change 195+6*(u.device (kind low)).cost=_;rw [Byte.cost]
  have f : L.decode ((rim k).action s)=Five.Triple.Four.returned s := by
    change Five.Triple.Four.returned (Three.Loop.back k ((rim k).action s))=_
    rw [rim_back]
  have p := bounds low v.length i lt
  have n : ticks low+13*k=1235 ∧ cells low+19*k=1807 := timing low
  rw [Three.Cards.recurrent_after,g,after_after,after_after,j,f,
    show 130+(247+time 675)=7935 by rfl,show 190+(290+Quad.cells 675)=7363 by rfl,
    show ticks low-date low v.length i+(13*k+7935)=9170-date low v.length i by omega,
    show cells low-date low v.length i+(19*k+7363)=9170-date low v.length i by omega,
    ←Three.Cards.run_after] at r
  rcases select s c with l|l
  · rw [l] at r
    exact ⟨r.1,Or.inl r.2⟩
  rw [l] at r
  exact ⟨r.1,Or.inr r.2⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic.Alter
