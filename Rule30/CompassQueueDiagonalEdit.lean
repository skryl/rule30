import Rule30.CompassQueueDiagonalColumn

/-!
An initial one-site intervention can remain invisible to a fixed
column until its exact intercept, and still disable a specified
positive wake far later. The comparison is at the original date.
We do not assume that the altered row encodes a valid Queue.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Diagonal

open Ruler (frame)
open Pulse (Word)
open Siren.Wake (Send Third pulse edit prefixRead suppress)
open CTS (Program)
open Plan (Target)

/-- Change just the initial cell on the crossing ray. The first
column disagreement is sharp. The upper part of the future is the
same as making that edit at the future date instead. -/
theorem early (x : Row) (d : Nat) :
    (∀ s<d+2, column (edit x d) s=column x s) ∧
    column (edit x d) (d+2)≠column x (d+2) ∧
    ∀ t, ∀ i≥ -2-(d:Int), edit (frame x t) d i=frame (edit x d) t i := by
  have e : Rightmost (edit x d) x (-2-↑d) := by
    refine ⟨by simp [edit],?_⟩
    intro i hi
    rw [edit,if_neg (by omega)]
  have f : ∀ i> -(↑(d+2:Nat):Int), edit x d i=x i := fun i h => e.2 i (by omega)
  refine ⟨earlier f,?_,?_⟩
  · have b := (Ruler.front e (d+2)).1
    rwa [frame,frame,show -2-(d:Int)+↑(d+2:Nat)=0 by omega] at b
  intro t i hi
  have z := Ruler.front e t
  rw [edit]
  split
  · next v =>
    rw [v]
    have a (r s : Bool) (h : r≠s) : (!s)=r := by cases r <;> cases s <;> simp_all
    exact a _ _ z.1
  · next v => exact (z.2 _ (by omega)).symm

theorem switched (q : Program) (j : Nat) (w : Word) {x : Row} {t : Nat}
    (h : frame x t=install q j (true::true::w)) :
    let p := panel q
    let d := p.distance (j+4)
    let y := edit x d
    let u := t+p.P*(2^j*9)
    (∀ s<d+2, column y s=column x s) ∧ column y (d+2)≠column x (d+2) ∧
      pulse (frame x u) d=true ∧ pulse (frame y u) d=false ∧
      Send p.P (frame x t) ∧ ¬Send p.P (frame y t) ∧
      Third p.P (frame x t) (2^j*73) ∧ Third p.P (frame y t) (2^j*25) := by
  let d := (panel q).distance (j+4)
  have a := early x d
  have z : -2-(d:Int)=(panel q).tap (j+4) := ((panel q).geometry _).2.1
  have g := a.2.2 t
  rw [h] at g
  have b := Siren.Wake.bounded q j w (y:=frame (edit x d) t)
    (fun i l => (Siren.Wake.agree q j w i l).trans (g i (by omega)))
  have f := suppress q j w
  refine ⟨a.1,a.2.1,?_,?_,?_,?_,?_,b⟩
  · rw [Ruler.add,h];exact f.1
  · rw [Ruler.add,←prefixRead g _ _ (Nat.le_refl d)]
    exact f.2.1
  · rw [h];exact f.2.2.2.2.1
  · rintro ⟨r,v,l⟩
    rw [v.unique b] at l
    exact f.2.2.2.2.2 ⟨_,f.2.2.2.1,l⟩
  rw [h];exact f.2.2.1

/-- Every authenticated positive signal has such an initial-site
counterfactual, including those arbitrarily late in generated trains. -/
theorem generated (p : Target) (w : Word) {m t : Nat}
    (g : Siren.At p w m t) (a : Siren.Wake.Out p w t) :
    let x := Siren.input p w
    let q := panel (Siren.target p).prog
    ∃ d, (∀ s<d+2, column (edit x d) s=column x s) ∧
      column (edit x d) (d+2)≠column x (d+2) ∧ ¬Send q.P (frame (edit x d) t) := by
  obtain ⟨j,_,h⟩ := (Siren.sound (Siren.ready p w) g).2
  obtain ⟨v,e⟩ := (Siren.Wake.qualified p w g).mp a
  rw [e] at h
  have b := switched (Siren.target p).prog j v h
  exact ⟨_,b.1,b.2.1,b.2.2.2.2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Diagonal
