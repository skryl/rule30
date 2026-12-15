import Rule30.DoubleTapeThreeEndRun
import Rule30.DoubleTapeCascadeSync

/-! A finite bound for pulling a fixed period-101 exterior through
an arbitrary number of inverse commands. Each 010 in the image
determines a high predecessor bit and shields its whole west side. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Finish
open Ruler
set_option Elab.async false

variable {x y : Row} {s : Script} {q z : State} {k : Key} {i t n : Nat}

open Direction.Cascade (Peak)

private theorem pull {j i : Int} (h : ∀ r<j, frame x 1 r=frame y 1 r)
    (l : i+2<j) (b : Peak (frame y 1) i) :
    ∀ r≤i, x r=y r := by
  have a : Peak (frame x 1) i := by
    rw [Peak,h _ (by omega),h _ (by omega),h _ l]
    exact b
  have pair (d : Nat) : x (i-d)=y (i-d) ∧
      (x (i-d) || x (i-d+1))=(y (i-d) || y (i-d+1)) := by
    induction d with
    | zero => simp [a.pin,b.pin]
    | succ d ih =>
      have e := h (i-↑(d+1:Nat)) (by omega)
      rw [tick,tick,show i-↑(d+1:Nat)+1=i-↑d by omega,
        show i-↑(d+1:Nat)+2=i-↑d+1 by omega,ih.2] at e
      have g := (show ∀ u v w : Bool, (u ^^ w)=(v ^^ w) → u=v by decide) _ _ _ e
      rw [g,show i-↑(d+1:Nat)+1=i-↑d by omega,ih.1];simp
  intro r lr
  simpa only [show i-↑(i-r).toNat=r by omega] using (pair (i-r).toNat).1

def Edge (x : Row) (t : Nat) (j a : Int) :=
  (j-2+11*t)%101=a ∧ ∀ r<j, frame x t r=stock t (r-2)

private theorem back {j a : Int} (h : Edge x (t+1) j a) (k b : Int)
    (lo : 1<k) (e : (a-k-11)%101=b)
    (mark : Peak (stock 0) (a-k-1)) : Edge x t (j-k) b := by
  obtain ⟨m,h⟩ := h
  constructor
  · omega
  let y := shift (stock t) (-2)
  have v (r : Int) : frame y 1 r=stock (t+1) (r-2) := by
    rw [tick,stock.next]
    simp only [y,shift]
    congr 3 <;> omega
  have w (r : Int) : frame y 1 (j-k-1+r)=stock 0 (a-k-1+r) := by
    rw [v,stock,stock]
    apply bit.same
    omega
  have a1 : Peak (frame y 1) (j-k-1) := by
    have h0 := w 0
    simp only [Int.add_zero] at h0
    rw [Peak,h0,w,w]
    exact mark
  have u (r : Int) (hr : r<j) : frame (frame x t) 1 r=frame y 1 r := by
    rw [←Ruler.add,v,h _ hr]
  intro r hr
  exact pull u (by omega) a1 _ (by omega)

private theorem four {j : Int} (h : Edge x (t+4) j 25) : Edge x t (j-25) 57 := by
  have a := back h 6 8 (by decide) (by decide) (by unfold Peak;decide)
  have b := back a 4 94 (by decide) (by decide) (by unfold Peak;decide)
  have c := back b 3 80 (by decide) (by decide) (by unfold Peak;decide)
  have d := back c 12 57 (by decide) (by decide) (by unfold Peak;decide)
  rwa [show j-6-4-3-12=j-25 by omega] at d

theorem rewind {j : Int} (h : Edge x (5*n+4) j 25) : Edge x 0 (j-46*n-25) 57 := by
  induction n generalizing j with
  | zero => simpa using four (t:=0) h
  | succ n ih =>
    rw [show 5*(n+1)+4=(5*n+5)+4 by omega] at h
    have a := back (four h) 21 25 (by decide) (by decide) (by unfold Peak;decide)
    have b := ih a
    rwa [show j-25-21-46*n-25=j-46*↑(n+1:Nat)-25 by omega] at b

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Finish
