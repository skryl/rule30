import Rule30.BobbinWeftRipple

/-! A separate source-level intervention. Flip just the lower
operand on a generated page. Every continuation from that page
then reaches the opposite upper head one generation later.
The shifted sweep boundary and original reads are physical. This
does not assert that one Rule 30 edit synthesizes the changed queue. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Fifo.Gear
open Fifo.Gear.Ring (Pair Bank stage)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxRecDepth 12000

private theorem unchanged {w : Word} {i : Nat} {b : Bool} (h : w[i]?=some b) :
    w.set i b=w := by
  obtain ⟨e,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self e

private theorem flipLow (i : Index) (l r : Bank) (d : Pair) :
    let w := Counter.page i (l++d::r)
    let a := (Counter.data i d).2
    w[Counter.work l+Counter.low i]?=some a ∧
    Counter.replace w i l (inverse (Counter.data i d))=
      w.set (Counter.work l+Counter.low i) (!a) := by
  dsimp only
  have v := Counter.checked i d
  refine ⟨(Counter.point v.1 l r).1,?_⟩
  rw [Counter.replace,inverse,unchanged (Counter.point v.2.1 l r).1]

variable (c : Port) (x y : Word) {l r : Bank} {d : Pair}

theorem cause (e : c.accept x=false) (h : c.code x y=Counter.seed (l++d::r)) (n : Nat) :
    let w := l++d::r
    let t := sweepAt c x y w n
    let j := highAt c x y w l (n+1)
    let v := line source (seed c.task x y) t
    let u := Counter.work l+Counter.low (stage n)
    let a := (Counter.value d n).2
    let b := (Counter.value d (n+1)).1
    let altered := v.set u (!a)
    n≤time c.task x y t ∧
    seen c.task x y t v ∧ v[u]?=some a ∧
    Writes c.task x y j b ∧
    (∃z,line source z t=altered) ∧
    ∀z,line source z t=altered → (line source z j).head?=some (!b) := by
  let w := l++d::r
  let t := sweepAt c x y w n
  let i := stage n
  let z := Counter.replace (Counter.page i w) i l (inverse (Counter.data i d))
  obtain ⟨_,g,q,a,s⟩ := running c x y e h n
  have f := flipLow i l r d
  have u := Counter.response i l r d (inverse (Counter.data i d))
  dsimp only
  rw [a,←Counter.state d n]
  refine ⟨g,s,f.1,(operands _ _ _ e h (n+1)).2,?_,?_⟩
  · exact ⟨_,(Fifo.Spool.restart _ _ 0).1⟩
  intro v k
  rw [←f.2] at k
  have y0 : line source v t=z := k
  have p : z.length=Counter.work w+Ring.cost i := by
    simp only [z,Counter.replace,List.length_set,Counter.pageSize]
  have m := Fifo.produced v t
  have b : Fifo.phase t=phi i := q
  rw [Fifo.read,y0,b,p] at m
  have u0 : line source v (sweepAt c x y w (n+1))=Counter.output (phi i) z := by
    rw [sweepAt,Counter.time,←Nat.add_assoc]
    exact m
  have v1 : (Counter.output (phi i) z)[Counter.work l+Counter.high (stage (n+1))]?=
      some (Counter.inc (inverse (Counter.data i d))).1 := u.2
  obtain ⟨r0,_⟩ := List.getElem?_eq_some_iff.mp v1
  have k0 := (peek u0 _ r0).trans v1
  have change : (Counter.inc (inverse (Counter.data i d))).1=(!(Counter.value d (n+1)).1) := by
    rw [Counter.value,←Counter.state]
    simp [Counter.inc,inverse,i]
  rw [change] at k0
  exact k0

end Rule30.ForwardLoom.Bobbin.Weft
