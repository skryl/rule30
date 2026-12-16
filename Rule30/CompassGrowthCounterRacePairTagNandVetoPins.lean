import Rule30.CompassGrowthCounterRacePairTagNandVetoFront

/-!
Two stationary logic traces on the unedited command pair.
Site 10 gives the complemented second input, the first input,
and their conjunction on three successive ticks. Site 11 gives
the second input, the complemented first input, and NAND. At
two later dates site 8 also carries that NAND.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
namespace Veto
open Queue.Flare (bit)
open Cancel (meet)
open Center.Reverse (word)

def data (x y : Bool) (e : Nat) :=
  58+2^7*((10+4*x.toNat+32*y.toNat)+2^6*e)

def Table (x y : Bool) (r : Nat → Row) :=
  r 0 8=x ∧ r 0 11=y ∧
  r 1 8=false ∧ r 1 9=(!x) ∧ r 1 10=(!y) ∧
  r 2 9=(!(x && y)) ∧ r 2 10=x ∧ r 2 11=true ∧
  r 3 10=(x && y) ∧ r 3 11=(!x) ∧
  r 5 8=(!(x && y)) ∧ r 5 11=(!(x && y)) ∧ r 9 8=(!(x && y))

def test (x y : Bool) (e : Nat) := view (-1) (data x y e)

private theorem table (x y : Bool) (e : Fin 64) (h : y=false → e.val=16) :
    Table x y (test x y e.val) := by
  cases y
  · rw [h rfl]
    cases x <;> unfold Table <;> decide
  clear h
  revert e
  cases x <;> unfold Table <;> decide

theorem packed_data (n : Nat) (x y : Bool) :
    let z := pointIn (panel n y) x
    let e := word z 12 6
    word z (-1) 19=data x y e ∧ (y=false → e=16) := by
  let z := pointIn (panel n y) x
  have g := initial n y
  have f : word z (-1) 7=58 := by
    rw [Center.words_equal (y:=fun j => bit (12+39*9+j)) (b:=-1)
      (fun i l => by
        rw [show z=pointIn (panel n y) x by rfl,pointIn,Growth.replace,if_neg (by omega),
          g.pure _ (by omega)]
        apply Queue.Flare.same
        unfold Cancel.color
        omega)]
    decide +kernel
  have q : panel n y 10=false ∧ panel n y 11=y := by
    cases y
    · have p := alone n
      rw [panel,tick_eq,seed,if_neg (by decide)]
      exact p.2.2.2.2
    exact first_pins n
  have p : word z 6 6=10+4*x.toNat+32*y.toNat := by
    change (z 6).toNat+2*((z 7).toNat+2*((z 8).toNat+2*((z 9).toNat+
      2*((z 10).toNat+2*((z 11).toNat+2*0)))))=_
    simp [z,pointIn,Growth.replace,g.loaded.six,g.loaded.seven,g.loaded.nine,q.1,q.2]
    omega
  change word z (-1) 19=data x y (word z 12 6) ∧ (y=false → word z 12 6=16)
  constructor
  · rw [show 19=7+(6+6) by decide,cat,cat _ _ 6 6,f,
      show (-1:Int)+↑(7:Nat)=6 by decide,show (6:Int)+↑(6:Nat)=12 by decide,p,data]
  intro b
  subst y
  have h : word z 12 6=word (narrow 0) 12 6 := by
    apply Center.words_equal
    intro i l
    rw [show z=pointIn (panel n false) x by rfl,pointIn,Growth.replace,if_neg (by omega)]
    have a := cold_sample n 0 (12+↑i) (by omega) (by omega)
    rw [run] at a
    exact a
  rw [h];decide +kernel

theorem circuit (n : Nat) (x y : Bool) :
    Table x y (run (pointIn (panel n y) x)) := by
  let z := pointIn (panel n y) x
  have g := packed_data n x y
  have c := table x y ⟨word z 12 6,Center.Reverse.short ..⟩ g.2
  rw [Table]
  repeat' rw [packed g.1 (by decide) (by decide)]
  exact c

theorem traces (n : Nat) (x y : Bool) :
    Table x y (run (run (code.row (input n x y)) (tick n))) := by
  rw [encoded,arrives]
  exact circuit n x y

def set (z : Row) (a b : Bool) := Growth.replace (put z a) 10 (!b)

theorem replace_inputs (n : Nat) (x y a b : Bool) :
    let z := run (code.row (input n x y)) (tick n+1)
    let u := set z a b
    u 9=(!a) ∧ u 10=(!b) ∧ (∀i,i≠9 → i≠10 → u i=z i) ∧
    step u 8=a ∧ step u 9=(!(a && b)) := by
  rw [encoded,run_add,arrives]
  let z := step (pointIn (panel n y) x)
  have g := initial n y
  have p : z 7=true := by
    dsimp only [z]
    rw [g.copy,put,Growth.replace,if_neg (by decide)]
    exact g.loaded.next.seven
  have q : z 8=false := (g.pins x).2.1
  change set z a b 9=(!a) ∧ set z a b 10=(!b) ∧
    (∀i,i≠9 → i≠10 → set z a b i=z i) ∧
    localRule (set z a b 7) (set z a b 8) (set z a b 9)=a ∧
    localRule (set z a b 8) (set z a b 9) (set z a b 10)=(!(a && b))
  refine ⟨by simp [set,put,Growth.replace],by simp [set,Growth.replace],?_,?_⟩
  · intro i u v
    simp [set,put,Growth.replace,u,v]
  cases a <;> cases b <;> simp [set,put,Growth.replace,p,q,localRule]

end Veto

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
