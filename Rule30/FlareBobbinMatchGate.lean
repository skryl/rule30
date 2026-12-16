import Rule30.FlareBobbinMatchLayout

/-! The first occupied period completely determines the gate. One track alone forms the permanent shield after nine ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open ForwardLoom.Bobbin.Machine (Wire)
open Pulse (Word)
open Center.Reverse (word)
open Center (word_bit)
open Fast (Clock Top)
open Port (Rest)
open Resend (opened)
open Resend.Train (packet)
set_option Elab.async false
variable {i j k t r n : Nat} {x : Row} {a : Int} {w : Word} {u v : Bool}

def reference (n : Nat) (u v : Bool) := Rounds.install n (tile u v)

/-- The tail from site n plus 143 onward is unrestricted. -/
def Face (x : Row) (n : Nat) (u v : Bool) :=
  ∀ z<site n+143,x z=reference n u v z

private theorem blankPeriod : ∀ i : Fin 143,
    (tile false false).testBit i.val=bit (47+↑i.val) := by decide +kernel

theorem head (l : k≤(lengths w).1) (r : k≤(lengths w).2) :
    Face (board w) (11*k) (decide (k=(lengths w).1)) (decide (k=(lengths w).2)) := by
  intro z hz
  by_cases h : z<site (11*k)
  · rw [reference,Rounds.install,if_pos h]
    by_cases q : z<site 0
    · rw [board,Rounds.install,if_pos q]
      exact same (by unfold site;omega)
    let m := (z-site 0).toNat/143
    let b := (z-site 0).toNat%143
    have f : m<k ∧ b<143 ∧ z=site (11*m)+↑b := by
      unfold m b site
      unfold site at *
      omega
    have v := installed (w:=w) (k:=m) (by omega) f.2.1
    rw [←f.2.2,stripe,decide_eq_false (by omega),decide_eq_false (by omega),
      blankPeriod ⟨b,f.2.1⟩] at v
    exact v.trans (same (by dsimp;unfold site at *;omega))
  obtain ⟨d,rfl⟩ : ∃ d : Nat,z=site (11*k)+↑d := ⟨(z-site (11*k)).toNat,by omega⟩
  rw [installed (by omega) (by omega)]
  exact (Rounds.initial (11*k) _ d).symm

theorem atFront (w : Word) :
    let k := min (lengths w).1 (lengths w).2
    Face (board w) (11*k) (decide (k=(lengths w).1)) (decide (k=(lengths w).2)) :=
  head (Nat.min_le_left ..) (Nat.min_le_right ..)

theorem topRef (n : Nat) (u v : Bool) : Top (reference n u v) (site n) (tile u v) :=
  Rounds.initial _ _

theorem restRef (n : Nat) (u v : Bool) : Rest (reference n u v) (site n) :=
  ⟨Rounds.base _ _,(Rounds.packed (topRef n u v) 9).trans
    (by cases u <;> cases v <;> decide +kernel)⟩

theorem Face.cell (p : Face x n u v) (l : a+↑t<site n+143) :
    run x t a=run (reference n u v) t a := by
  apply light_cone
  intro i _ hi
  exact p i (by omega)

theorem Face.window (p : Face x n u v) (l : a+↑r+↑t≤site n+143) :
    Center.Reverse.word (run x t) a r=
      Center.Reverse.word (run (reference n u v) t) a r := by
  apply Center.words_equal
  intro i hi
  exact p.cell (by omega)

theorem Face.rest (p : Face x n u v) : Rest x (site n) := by
  have b := restRef n u v
  constructor
  · intro z h
    exact (p z (by omega)).trans (b.1 z h)
  exact (p.window (a:=site n) (r:=9) (t:=0) (by omega)).trans b.2

theorem Face.shield (p : Face x n u v) (d : u≠v) :
    Rounds.Protected (run x 9) (n+1) 10 := by
  have s := Rounds.closes (restRef n u v).ready.armed (topRef n u v)
    (by cases u <;> cases v <;> first | contradiction | decide +kernel)
  have f : gate (n+1)=site n+10 := by unfold site gate;omega
  constructor
  · intro z h
    exact (p.cell (by omega)).trans (s.1 z h)
  have w := p.window (a:=gate (n+1)) (r:=9) (t:=9) (by omega)
  rw [w]
  exact s.2

theorem Face.safe (p : Face x n u v) (d : u≠v) :
    ForwardLoom.Bobbin.Machine.protectedRun x n :=
  .inr ⟨0,0,0,.start p.rest,by intros;omega,p.shield d⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
