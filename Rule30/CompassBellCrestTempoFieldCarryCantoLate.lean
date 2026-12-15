import Rule30.CompassBellCrestTempoFieldCarryCantoSource

/-! One literal tape has genuine marked launches after every bound. The separate diagnostics can be made at any one of those launches. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat origin)


open Alto (system)

def exampleWord : Word := [false,false,false,true]

theorem positive : Chime.root (Trill.seq exampleWord)=true := by
  have a : SparseTag.questions exampleWord=[[true,true]] := by decide +kernel
  have b : Nat.log2 2=1 := Nat.log2_two_pow (n:=1)
  rw [Trill.seq,Duet.data,a,Duet.serial,List.flatMap_cons,Duet.digits,Duet.width,
    show [true,true].length=2 by rfl,b]
  decide +kernel

theorem unbounded (w : Word) (p : Chime.root (Trill.seq w)=true) (k : Nat) :
    let j := 3*k+1
    let u := day (Coda.last w 1) k
    let v := Chime.date (Trill.seq w) (Trill.startTurn w+j)
    let x := Chime.go (Duet.entry w) v
    let y := Chime.go (Duet.entry w) (v+1)
    k<u ∧ x.tape.length=64*(k+2) ∧
      x.tape.head?=some true ∧ y.tape.head?=some true ∧ Chime.target.marked y ∧
      Read (system w) u true true ∧ report (system w) (u+1) ∧
      (∀t,¬broken (system w) t) ∧
      ∀e,Read (edited w k e) u true true ∧ report (edited w k e) (u+1) ∧
        (∀t,broken (edited w k e) t ↔ t=u+lag e) ∧
        (∀t,u+1<t → ¬report (edited w k e) t) := by
  dsimp only
  have g := paired w (3*k+1)
  have q := all p k
  have b := Trill.loop w k
  have c := (Chime.returns (Trill.seq w) (k+1)).2
  have d := (Chime.letters (Trill.seq w) (k+1)).1
  have f := (Chime.returns (Trill.seq w) (k+1)).1.trans p
  rw [b,c]
  rw [b,d,f] at g
  obtain ⟨_,a,_,z⟩ := Chime.consecutive (Trill.seq w) (Chime.visit (Trill.seq w) (k+1))
  rw [f,c] at a
  rw [d,c] at z
  have r : report (system w) (day (Coda.last w 1) k+1) := by
    exact Or.inr (((normal (loaded p)).asks _).mpr ⟨k,rfl,middle (loaded p) _⟩)
  refine ⟨by rw [date];omega,Chime.unbounded _ _,a,z,
    (Chime.recurring _ _).mpr p,g,r,intact (loaded p),?_⟩
  intro e
  have m := q e (3*k+1)
  dsimp only at m
  rw [b,d,f,if_neg (by omega)] at m
  exact ⟨m,(reports (loaded p) k e _).mpr ⟨by omega,r⟩,onset p k e,
    fun t l u => Nat.not_le_of_lt l ((reports (loaded p) k e t).mp u).1⟩



end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
