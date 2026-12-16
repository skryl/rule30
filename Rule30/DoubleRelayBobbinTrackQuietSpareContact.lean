import Rule30.DoubleRelayBobbinTrackQuietSpare

/-! At its first high in moving column 3 the upper mark has
already complemented column 2. Two ticks later the western input
is exactly the complement of the stored bit regardless of the
entire suffix above the mark. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
set_option Elab.async false

variable {x : Row} {a : Int} {m : Nat} {b : Bool}

theorem Ready.meet (h : Ready x a m b) :
    atRay x a (2*m+2) 0=true ∧ atRay x a (2*m+2) 1=false ∧
    atRay x a (2*m+2) 2= !b ∧ atRay x a (2*m+2) 3=true ∧ atRay x a (2*m+2) 4=false := by
  have d := h.memory (2*m+1) (Nat.le_refl _)
  rw [phase,decide_eq_true (by omega),Bool.and_true] at d
  have g := h.waiting (2*m+1) (by omega)
  have f : atRay x a (2*m+1) 4=true := by
    rw [atRay,show a+↑(2*m+1:Nat)+4=a+↑(distance m)-↑(2*m+1:Nat)+0 by unfold distance;omega]
    exact h.first _ (by omega)
  have u : atRay x a (2*m+1) 5=true := by
    rw [atRay,show a+↑(2*m+1:Nat)+5=a+↑(distance m)-↑(2*m+1:Nat)+1 by unfold distance;omega]
    exact h.second _ (by omega)
  have q :
      ∀i : Int,atRay x a (2*m+2) i=localRule (atRay x a (2*m+1) i)
        (atRay x a (2*m+1) (i+1)) (atRay x a (2*m+1) (i+2)) := next _
  simp only [q,show (0:Int)+1=1 by decide,show (0:Int)+2=2 by decide,
    show (1:Int)+1=2 by decide,show (1:Int)+2=3 by decide,show (2:Int)+1=3 by decide,
    show (2:Int)+2=4 by decide,show (3:Int)+1=4 by decide,show (3:Int)+2=5 by decide,
    show (4:Int)+1=5 by decide,d.1,d.2.1,d.2.2,f,g,u,localRule]
  cases b <;> simp

theorem Ready.last (h : Ready x a m b) :
    atRay x a (2*m+3) 0=b ∧ atRay x a (2*m+3) 1=true ∧ atRay x a (2*m+3) 2=b := by
  obtain ⟨u,v,d,e,_⟩ := h.meet
  rw [next (2*m+2),next (2*m+2),next (2*m+2)]
  change localRule _ (atRay x a (2*m+2) 1) (atRay x a (2*m+2) 2)=_ ∧
    localRule _ (atRay x a (2*m+2) 2) (atRay x a (2*m+2) 3)=_ ∧
    localRule _ (atRay x a (2*m+2) 3) (atRay x a (2*m+2) 4)=_
  rw [u,v,d,e]
  cases b <;> simp [localRule]

theorem Ready.read (h : Ready x a m b) : atRay x a (duration m) 0= !b := by
  rw [duration,next,show (0:Int)+1=1 from rfl,h.last.1,h.last.2.1]
  simp [localRule]

theorem Ready.aperture (h : Ready x a m b) (s : Nat) (l : s<duration m) :
    (atRay x a s 0 || atRay x a s 1)=true ∧ (s%2=0 → atRay x a s 0=true) := by
  unfold duration at l
  rcases (show s≤2*m+1 ∨ s=2*m+2 ∨ s=2*m+3 by omega) with d|rfl|rfl
  · have v := h.memory s d
    rw [v.1,v.2.1]
    constructor
    · cases phase b s <;> decide
    intro e
    simp [phase,e]
  · simp [h.meet.1]
  exact ⟨by simp [h.last.2.1],fun e => by omega⟩

theorem Ready.detect (h : Ready x a m b) :
    (∀s<duration m-2,atRay x a s 3=false) ∧
    atRay x a (duration m-2) 3=true ∧ atRay x a (duration m-2) 2= !b := by
  rw [duration,show 2*m+4-2=2*m+2 by omega]
  exact ⟨h.waiting,h.meet.2.2.2.1,h.meet.2.2.1⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
