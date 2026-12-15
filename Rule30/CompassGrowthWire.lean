import Rule30.CompassGrowthBridge

/-!
One cell can suppress the final direction write. Two ticks before
the last test, raise its flag ray. The target has its ordinary old
value immediately before the write, but the two controlling bits
are now both zero. This covers either parity of the tap distance.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth
open Ruler (frame)

private def readBit (x : Row) (r : Int) (t i : Nat) := frame x t (r+↑i)

private theorem advance (x : Row) (r : Int) (t i : Nat) :
    readBit x r (t+1) i=(readBit x r t i ^^
      (readBit x r t (i+1) || readBit x r t (i+2))) := by
  simp [readBit,Pulse.update,Int.add_assoc]

private theorem redirect (x : Row) (r : Int)
    (a : x (r+1)=false) (b : x (r+2)=false) (c : x (r+3)=false)
    (d : x (r+4)=false) (f : x (r+6)=true) :
    let y := replace x (r+2) true
    frame x 2 r=x r ∧ frame y 2 r=x r ∧
      frame x 2 (r+2)=true ∧ frame y 2 (r+2)=false ∧
      frame x 3 r=(!x r) ∧ frame y 3 r=x r := by
  let y := replace x (r+2) true
  suffices g : readBit x r 2 0=x r ∧ readBit y r 2 0=x r ∧
    readBit x r 2 2=true ∧ readBit y r 2 2=false ∧
    readBit x r 3 0=(!x r) ∧ readBit y r 3 0=x r by
    simpa [readBit,y] using g
  simp only [advance]
  simp [readBit,y,replace,Ruler.origin,a,b,c,d,f,show r≠r+2 by omega]

namespace Deck
variable (d : Deck)

theorem suppress {p : Point} (h : d.Valid p)
    (u : p.age+2=d.finish p.control) :
    let x := d.row p
    let r := d.tap p.control
    let y := replace x (r+2) true
    x (r+2)=false ∧
      frame x 2 r=p.out ∧ frame y 2 r=p.out ∧
      frame x 2 (r+2)=true ∧ frame y 2 (r+2)=false ∧
      frame x 3 r=(!p.out) ∧ frame y 3 r=p.out := by
  let r := d.tap p.control
  have g := d.closing h
  have path := g.path
  have edge : d.tip p.age=r+5 ∨ d.tip p.age=r+6 := by
    have e : d.tip (d.finish p.control)=r+1 ∨ d.tip (d.finish p.control)=r+2 :=
      (d.tape.deeper p.control).positions
    unfold tip at e ⊢
    omega
  have gap (i : Int) (a : 1≤i) (b : i≤4) : d.row p (r+i)=false :=
    path.gap _ (by unfold r;omega) (by omega)
  have w : d.row p (r+6)=true := by
    rcases edge with a|a
    · rw [show r+6=d.tip p.age+1 by omega];exact path.second
    rw [←a];exact path.first
  have s := redirect (d.row p) r (gap 1 (by decide) (by decide))
    (gap 2 (by decide) (by decide)) (gap 3 (by decide) (by decide))
    (gap 4 (by decide) (by decide)) w
  dsimp only at s
  unfold r at s
  rw [g.bit] at s
  exact ⟨gap 2 (by decide) (by decide),s⟩

end Deck
end Rule30.Rotor.Front.Pair.Compass.Growth
