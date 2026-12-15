import Rule30.ForwardLoomBlinkLanguage

/-! The ordinary transition through every earlier legal launch.
Both the unmarked one and the zero are rejected. The marked one
at the positive endpoint has the opposite direction. -/
namespace Rule30.SparseTag.Ratio.Blink
open ForwardLoom.Blink (Window plan falling rising)
open ForwardLoom.Glass (slot)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Focus.Path (elapsed state)
open Dial (Word)

variable (n : Nat) {w : Bits} {i : Nat}

def atSite (w : Bits) (i : Nat) :=
  slot (clock n (launch 0 w)) i+↑(stamp n w i)
def atRow (w : Bits) (i : Nat) := run (clock n (launch 0 w)).x (stamp n w i)

theorem window (e : Nat) (l : i<index n) :
    Window (clock n e) (panel n) i :=
  (mount n).light (selected n) e (by change 3*i+4≤3*index n+1;omega)

theorem live (h : Word n w) (u : i≤index n) :
    Focus.Path.live program w i ∧ ∃b v,(state program w i).tape=b::v := by
  rcases h with rfl|⟨m,_,rfl⟩
  · exact Lens.existsAt n true u
  refine ⟨fun j _ => Dial.forever n m j,?_⟩
  cases g : (state program (Dial.silent n m) i).tape with
  | nil => exact False.elim (Dial.forever n m _ g)
  | cons b v => exact ⟨b,v,rfl⟩

theorem history (h : Word n w) (l : i<index n) :
    let c := clock n (launch 0 w)
    let x := atRow n w i
    let r := atSite n w i
    let s := state program w i
    c.parse (c.row (elapsed program w i)) (3*i) s.tape=true ∧
    s.tape.head?=some (x r) ∧ ¬falling x r ∧ (rising x r ↔ s.tape.head?=some true) := by
  obtain ⟨a,b,v,g⟩ := live n h (Nat.le_of_lt l)
  obtain ⟨k,r,q⟩ := ForwardLoom.Blink.read target w (window n (launch 0 w) l)
    (ForwardLoom.Blink.calibrated program (plan target) (index n) (Nat.le_of_lt l)) rfl a g
  have no : ¬Mark (state program w i) := by
    rcases h with rfl|⟨m,_,rfl⟩
    · exact (path n i l).2
    exact fun z => Dial.no n m ⟨_,z⟩
  have e := (Focus.Path.reaches a).2
  refine ⟨((clock n (launch 0 w)).parsed (n:=elapsed program w i) e ..).mpr ⟨rfl,rfl⟩,
    ?_,fun u => no (r.mp u),q.trans ?_⟩
  · rw [g,List.head?_cons]
    exact congrArg some k.symm
  rw [g,List.head?_cons,Option.some.injEq]
  exact and_iff_left_of_imp (fun f z => no ⟨z,by rw [g,f];rfl⟩)

theorem signal :
    let w := raw n true
    let c := clock n (launch 0 w)
    let x := atRow n w (index n)
    let r := atSite n w (index n)
    let s := state program w (index n)
    Couple.Path target w (index n) ∧ Mark s ∧
    c.parse (c.row (age n)) (address n) s.tape=true ∧
    r=head n ∧ x r=true ∧ falling x r := by
  have q := (Focus.Path.reaches (p:=program) (path n).live).2
  rw [←ageEq] at q
  refine ⟨path n,marked n,((clock n (launch 0 (raw n true))).parsed
    (n:=age n) q ..).mpr ⟨rfl,rfl⟩,?_⟩
  have u : atSite n (raw n true) (index n)=head n := by
    rw [atSite,terminal]
    exact location ..
  have z : atRow n (raw n true) (index n)=contact n (launch 0 (raw n true)) := by
    rw [atRow,terminal];rfl
  rw [u,z,actual,on]
  exact ⟨rfl,rfl,((signed n _).2.2.2).mpr (on n)⟩

end Rule30.SparseTag.Ratio.Blink
