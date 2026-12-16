import Rule30.WatchHeadCanalRetimeResult

/-! A different choice of controls performs all four timing maps
and leaves every cell of the two non-sending orbits unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
open Meter.Thirteen.Link (bearing distance)
open Meter.Thirteen.Split
namespace Silent

def preserves : Gate → Bool
  | .early | .invert => false
  | _ => true

def Preserving (G : Nat → Gate) := ∀j,preserves (G j)=true

variable {G : Nat → Gate} {g : Gate} {x : Row} {y : Nat → Row} {a : Bool}
  {b : Int} {n t : Nat}

theorem clear (h : Sends y b .clear a) :
    y 13 (b+36)=true ∧ y 32 (b+34)=true ∧ y 46 (b+17)=true := by
  have l := (range (out .clear a)).1
  refine ⟨?_,?_,?_⟩
  · simpa [sees,probe,Int.add_assoc] using (h.1 13 (by omega)).2
  · simpa [sees,probe,Int.add_assoc] using (h.1 32 (by omega)).2
  simpa [sees,probe,Int.add_assoc] using (h.1 46 (by omega)).2

theorem mirror (h : Sends y b .mirror a) :
    y 13 (b+36)=true ∧ y 39 (b+25)=(!a) ∧ y 46 (b+17)=true := by
  have l := (range (out .mirror a)).1
  refine ⟨?_,?_,?_⟩
  · simpa [sees,probe,Int.add_assoc] using (h.1 13 (by omega)).2
  · simpa [sees,probe,Int.add_assoc] using (h.1 39 (by omega)).2
  simpa [sees,probe,Int.add_assoc] using (h.1 46 (by omega)).2

set_option maxHeartbeats 3000000 in
theorem ambient (p : preserves g=true) (l : t<129) (e : port g t≠0) :
    port g t≤40 ∧ ground (11+t) (40-port g t)=false := by
  have z : ∀f,∀i : Fin 129,preserves f=true → port f i.val≠0 →
      port f i.val≤40 ∧ ground (11+i.val) (40-port f i.val)=false := by
    intro f;cases f <;> decide +kernel
  exact z g ⟨t,l⟩ p e

theorem undisturbed (p : Preserving G) (h : Lower x (bearing n) (11+t)) :
    patch x n G t=x := by
  rw [patch]
  split
  · rfl
  rename_i l
  let j := (t-155)/129
  let i := (t-155)%129
  let u := port (G j) i
  let d := station (inlet n) j
  have q : Lower x d (11+i) := by
    have v := Fork.westward h (j+1)
    rw [show bearing n-41*↑(j+1:Nat)=d by unfold d station inlet;omega] at v
    exact v.phase (by unfold i j;omega)
  change low x (d-41) u=x
  funext k
  rw [low]
  split
  · rename_i r
    obtain ⟨w,z⟩ := ambient (p j) (t:=i) (by unfold i;omega) r.1
    change u≤40 at w
    rw [show k=d-↑(40-u:Nat) by omega,q]
    exact z.symm
  rfl

theorem still (h : Line.Start x n (a,false)) (t : Nat) :
    Lower (run x t) (bearing n) (11+t) := by
  have v := Line.moveLow (d:=bearing n) ((h.localRow.waiting a).1 t).1
  change Lower (Line.path x n (a,false) t) (bearing n) (11+t) at v
  rwa [h.real] at v

theorem identical (h : Line.Start x n (a,false)) (p : Preserving G) :
    road x n G=run x := by
  funext t
  induction t with
  | zero => rfl
  | succ i ih => rw [roadStep,ih,undisturbed p (still h i)];rfl

theorem contacts (h : Line.Start x n (a,true)) (G : Nat → Gate) (j : Nat) :
    let d := station (inlet n) j
    let t := 155+129*j
    let z := road x n G
    let v := bits G a j
    (G j=.clear →
      z (t+13) (d-5)=true ∧ z (t+32) (d-7)=true ∧ z (t+46) (d-24)=true) ∧
    (G j=.mirror →
      z (t+13) (d-5)=true ∧ z (t+39) (d-16)=(!v) ∧ z (t+46) (d-24)=true) := by
  have r := (enters h).stage G j
  rw [nextStation] at r
  dsimp only
  have c (i : Nat) : road x n G (155+129*j+i)=chunk (run x 155) (inlet n) G j i := by
    rw [Nat.add_assoc,after];rfl
  rw [c,c,c,c]
  let d := station (inlet n) j
  rw [show station (inlet n) j-5=d-41+36 by unfold d;omega,
    show station (inlet n) j-7=d-41+34 by unfold d;omega,
    show station (inlet n) j-16=d-41+25 by unfold d;omega,
    show station (inlet n) j-24=d-41+17 by unfold d;omega]
  constructor <;> intro e <;> rw [e] at r
  · exact clear r
  exact mirror r

end Silent
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
