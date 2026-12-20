import Rule30.LampStopOctaveOps
import Rule30.LampStopOctaveCheck

/-!
A common 3552-tick operation slot for eight arrival states. The eight
permutations (including idle) and one merge suffice to compose arbitrary
finite-state transitions. The next slot never depends on the current
state when the initial tape is prepared.
-/
namespace Rule30.LampStop.Octave
open HiddenTile.Restart (Past)
open Grid.Revisit.PhaseCounter.Dock (tone)

def placePart (a : Part) (j : Int) (w : Row) := load a (plate a) j w

def block (x : Op) (j : Int) (w : Row) :=
  placePart x.one j (placePart x.two (x.one.port j)
    (placePart x.three (x.two.port (x.one.port j))
      (placePart x.four (x.three.port (x.two.port (x.one.port j))) w)))

def tape (j : Int) : List Op → Row → Row
  | [],w => w
  | x::v,w => block x j (tape (j-1224) v w)

variable {z w : Row} {j b : Int} {i : Fin 8} {a : Part} {x : Op} {v : List Op}

theorem pass (h : Edge z j a.src i) (u : ∀r,r<j → z r=placePart a j w r) :
    Edge (run z a.cost) (a.port j) a.dst (a.send i) ∧
    ∀r,r<a.port j → run z a.cost r=w r := travel h u (verified a i)

theorem step (h : Edge z j .a i) (u : ∀r,r<j → z r=block x j w r) :
    Edge (run z 3552) (j-1224) .a (x.apply i) ∧
    ∀r,r<j-1224 → run z 3552 r=w r := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,e⟩ := x.fits
  unfold block at u
  rw [←h₁] at h
  obtain ⟨a,b⟩ := pass h u
  rw [h₂] at a
  obtain ⟨c,d⟩ := pass a b
  rw [h₃] at c
  obtain ⟨f,g⟩ := pass c d
  rw [h₄] at f
  obtain ⟨k,l⟩ := pass f g
  rw [h₅] at k
  simp only [←run_add,e,x.ports] at k l
  exact ⟨k,l⟩

theorem flow (h : Edge z j .a i) (u : ∀r,r<j → z r=tape j v w r) :
    Edge (run z (3552*v.length)) (j-1224*↑v.length) .a (execute v i) ∧
    ∀r,r<j-1224*↑v.length → run z (3552*v.length) r=w r := by
  induction v generalizing z j i with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,run,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact ⟨h,u⟩
  | cons x v ih =>
    simp only [tape] at u
    obtain ⟨a,b⟩ := step h u
    rw [List.length_cons,show 3552*(v.length+1)=3552+3552*v.length by omega,run_add,
      show j-1224*↑(v.length+1:Nat)=j-1224-1224*↑v.length by omega]
    exact ih a b

theorem tape_append (j : Int) (u v : List Op) (w : Row) :
    tape j (u++v) w=tape j u (tape (j-1224*↑u.length) v w) := by
  induction u generalizing j with
  | nil => simp [tape]
  | cons x u ih =>
    rw [List.cons_append,tape,tape,ih,List.length_cons,
      show j-1224*↑(u.length+1:Nat)=j-1224-1224*↑u.length by omega]

theorem placePart_finite (h : Past w b) (l : b≤a.port j) :
    Past (placePart a j w) (b-4*↑a.cost) := by
  intro r u
  have g := h.underneath l (tone (a.src.phase+13)) a.cost
  rw [placePart,load,if_pos (by unfold Part.port at l;omega)]
  exact g r u

theorem Part.retreat (a : Part) (j : Int) : a.port j ≤ j := by
  have : a.cost≤1194 := by cases a <;> decide
  unfold Part.port
  omega

theorem block_finite (x : Op) (h : Past w b) (l : b≤j-1224) :
    Past (block x j w) (b-4*3552) := by
  rw [←x.ports] at l
  have r := placePart_finite h l
  have s := placePart_finite r (a:=x.three) (j:=x.two.port (x.one.port j))
    (by have := x.four.retreat (x.three.port (x.two.port (x.one.port j)));omega)
  have t := placePart_finite s (a:=x.two) (j:=x.one.port j)
    (by have := x.four.retreat (x.three.port (x.two.port (x.one.port j)))
        have := x.three.retreat (x.two.port (x.one.port j));omega)
  have k := placePart_finite t (a:=x.one) (j:=j)
    (by have := x.four.retreat (x.three.port (x.two.port (x.one.port j)))
        have := x.three.retreat (x.two.port (x.one.port j))
        have := x.two.retreat (x.one.port j);omega)
  rw [show b-4*↑x.four.cost-4*↑x.three.cost-4*↑x.two.cost-4*↑x.one.cost=
    b-4*3552 by have := x.fits.2.2.2.2.2;omega] at k
  exact k

theorem tape_finite (v : List Op) (h : Past w b) (l : b≤j-1224*↑v.length) :
    Past (tape j v w) (b-4*↑(3552*v.length:Nat)) := by
  induction v generalizing j with
  | nil => simpa [tape] using h
  | cons x v ih =>
    rw [List.length_cons] at l ⊢
    have g := ih (j:=j-1224) (by omega)
    have t := block_finite x (j:=j) g (by omega)
    rw [show b-4*↑(3552*v.length:Nat)-4*3552=b-4*↑(3552*(v.length+1):Nat) by omega] at t
    exact t

end Rule30.LampStop.Octave
