import Rule30.TransitRippleCascade

/-!
Two physical dependence checks. At launch vary D alone. At a high
crossing vary the written value, leaving the region to its right
unchanged. The next probe and next local decision depend on the
new bit even with an arbitrary continuation to its left. The
uncorrected ordinary runs are covered in TransitRippleCascade.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)
open HeadContact (Train)
open Post.Signal (index delay)

def put (x : Row) (j : Int) (b : Bool) : Row := fun k => if k=j then b else x k

variable {x : Row} {q : Low} {j : Int}

/-- When the neighboring program bit is set the detector of
TransitPostSignal applies directly, including to a zero command. -/
theorem Ready.signal (r : Ready x q) (h : q.b=true) : Post.Signal.Code x q.d := by
  obtain ⟨_,_,a,z,u,_⟩ := r.cells
  exact ⟨a,by rw [a,z,Bool.or_false],by rw [u,h,Bool.or_true]⟩

theorem Ready.gap (r : Ready x q) (g : Post.Signal.Reaches x j) (b : Bool) :
    frame (put x 15 b) (delay j) j=(x j ^^ b) := by
  have h := g.room
  have bound : j+2*index j=13 ∨ j+2*index j=14 := by unfold index;omega
  have blank : Link.Quiet (put x 15 b) j (index j) := by
    intro k l u
    rw [put,if_neg (by omega),g.blank k l (by omega)]
  rw [delay,blank.write,put,if_neg (by omega)]
  congr 1
  change (put x 15 b (j+2*index j+1) || put x 15 b (j+2*index j+2))=b
  rcases bound with u|u
  · rw [u]
    change (put x 15 b 14 || put x 15 b 15)=_
    simp [put,g.blank 14 (by omega) (by decide)]
  rw [u]
  change (put x 15 b 15 || put x 15 b 16)=_
  simp [put,r.cells.2.2.2.1]

namespace State
variable (s : State) (i : Nat)

theorem armed (v : visit s.encode i=true) :
    s.q.rail.Armed i s.encode := by
  obtain ⟨k,_,_,e⟩ := s.access i v
  rw [e]
  exact s.q.rail.armed i k

theorem fire (v : visit s.encode i=true) (b : Bool) :
    let j := s.q.rail.ray i
    frame (put s.encode 15 b) (delay j) j=(s.encode j ^^ b) := by
  have l := s.q.below i
  exact s.ready.gap (j:=s.q.rail.ray i) ⟨by omega,(s.armed i v).gap⟩ b

/-- This theorem allows a counterfactual change of the crossing
output. It does not assume the changed row is still a number code.
The delivered bit determines stop versus passage one cell farther. -/
theorem transfer (v : visit s.encode i=true) (y : Row)
    (same : ∀ j>s.q.rail.ray i, y j=frame s.encode (s.q.rail.duration i) j) :
    let e := s.q.rail
    let z := frame y (e.spacing i-e.duration i)
    Ready z s.q ∧ visit z i=true ∧ test z i=y (e.ray i) ∧
      written z i= !y (e.ray i) ∧
      (openTo z (e.distance i+1)=true ↔ y (e.ray i)=false) := by
  let e := s.q.rail
  let z := frame y (e.spacing i-e.duration i)
  have h := (s.armed i v).transfer same
  have a : e.Armed i z := h.1
  have p : HeadContact.probe z 15 (e.distance i)=y (e.ray i) := h.2
  have on := ((s.visited i).mp v).1
  have r : Ready z s.q := by
    intro j lo
    have l : e.ray i<13 := s.q.below i
    have g : z j=s.q.root.seed j := a _ (by omega)
    rw [g,s.q.start on]
  change Ready z s.q ∧ visit z i=true ∧ test z i=y (e.ray i) ∧
    written z i= !y (e.ray i) ∧ _
  refine ⟨r,?_,?_,?_,?_⟩
  · simp only [visit,r.observe,on,Bool.true_and,openTo.iff]
    exact a.reaches
  · rw [test,r.observe];exact p
  · rw [written,r.observe]
    have u := a.cycle.2.2
    exact u.trans (congrArg (!·) p)
  rw [openTo.iff]
  constructor
  · intro g
    exact p.symm.trans (g _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (e.bounds i).1)
      (Nat.lt_succ_self _))
  intro low j pos lt
  change j<e.distance i+1 at lt
  by_cases eq : j=e.distance i
  · rw [eq,p,low]
  exact a.reaches j pos (by omega)

end State
end Rule30.Transit.Ripple
