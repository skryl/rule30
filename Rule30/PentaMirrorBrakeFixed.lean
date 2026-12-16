import Rule30.PentaMirrorBrakeBoard
import Rule30.PentaMirrorScreen
import Rule30.PentaCounterCost

/-! One fixed static field for the universal receiver. Only finitely
many westbound cells vary with the supplied instance. -/
namespace Rule30.Penta.Mirror.Brake
set_option Elab.async false
set_option maxRecDepth 8192


open Toll.Station (cable uniform)
open Toll (plate sparse)
open DoubleRelay.Bobbin

theorem tableWidth (n : Nat) : (Pitch.alphabet n).size=5*(3*(46*n))+6 := by
  have h {n : Nat} (u : List (Counter.Symbol (Fin n))) :
      (u.flatMap (fun a => [Triad.Token.base a,.relay a,.clear a])).length=3*u.length := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,List.length_nil,Nat.mul_succ]
      omega
  change 5*(Pitch.table n).length+6=5*(3*(46*n))+6
  rw [Pitch.table,h,Counter.alphabet_length]

theorem width : Pitch.fixed.size=496116 :=
  (tableWidth Universal.size).trans
    (congrArg (fun n => 5*(3*(46*n))+6) Universal.size_eq)

theorem shapeFor {Q : Type} (c : Pitch.Code Q) (h : c.size=496116) :
    (Toll.Station.Driver.commonLine c).D=9922320 ∧ (Toll.Station.Driver.commonLine c).N=496116 :=
  ⟨congrArg (fun n : Nat => 20*n) h,h⟩

theorem shape : cable.D=9922320 ∧ cable.N=496116 := by
  unfold Toll.Station.cable
  exact shapeFor Pitch.fixed width

def posts := field cable.D cable.N

theorem repeatPosts (i : Nat) (l : place cable.D cable.N 0≤i) :
    posts (i+jump cable.D*78474)=posts i := same valid i l

variable (p : Two.CM.Table) (σ : Two.CM.State)

def init : Board := (uniform,{initial with west:=data p σ})

def execute : Nat → Board
  | 0 => init p σ
  | t+1 => advance posts (execute t)

theorem beginAt (x : Row) (D N : Nat) (a : Bits) :
    (x,{initial with west:=a})=(x,attach (run seed 0) (Mirror.preload D N a)) := rfl

theorem identical (t : Nat) :
    let z := Mirror.evolve p σ t
    execute p σ t=(z.1,attach (run seed t) z.2) := by
  dsimp only
  induction t with
  | zero =>
    rw [execute,Mirror.evolve,init,Mirror.init]
    dsimp only
    exact beginAt uniform cable.D cable.N (data p σ)
  | succ t ih =>
    let z := (Mirror.evolve p σ t).2
    have e : ∀i,z.mark i=true → gate (posts i) (read (run seed t) i)=z.color i := by
      intro i
      unfold z
      rw [laneAt,Mirror.split,add]
      dsimp only
      intro h
      rw [Mirror.shift,(marked _ _ _ _ _).mp h]
      exact agrees valid t
    rw [execute,ih,advance,sameStep _ _ _ _ e]
    rfl

def viewRow (t : Nat) := (execute p σ t).1

theorem ordinary (t : Nat) : (execute p σ t).2.ring=run seed t := by
  rw [identical];rfl

theorem alarm :
    (∀t,sparse (viewRow p σ) t ↔ plate.fires (viewRow p σ t)) ∧
    ((∃t,plate.fires (viewRow p σ t)) ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (viewRow p σ) t) ↔ Two.CM.Terminates p σ) := by
  have e : viewRow p σ=showRow p σ := by
    funext t
    rw [viewRow,identical];rfl
  rw [e]
  exact Mirror.fixed p σ

end Rule30.Penta.Mirror.Brake
