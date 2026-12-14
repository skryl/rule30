import Rule30.Quad.FunnelLoop

/-!
Two intervention tests with one shared return site. The third
data site can change the record exactly when the selector is one.
An edit of the chosen site alone sets the answer and the following
selector, including the following third site's writability.
-/
namespace Rule30.Quad.Funnel
open Radial (put protects)
open Shuttle (mark delay)

def third (x : Row) (i : Int) : Prop :=
  run (put x (i+3) true) 5 i ≠ run (put x (i+3) false) 5 i

def source (i : Int) (s : Bool) := if s then i+3 else i+2
def encode (s b : Bool) := if s then !b else b

def writeSource (x : Row) (i : Int) (b : Bool) :=
  put x (source i (x (i+1))) (encode (x (i+1)) b)

variable {x : Row} {j i : Int} {n d : Nat}

theorem Armed.edit (h : Armed x j n d) (lt : slot j n d<i) (b : Bool) :
    Armed (put x i b) j n d :=
  Shuttle.edit h lt b

theorem Armed.third (h : Armed x j n d) (g : Guard x (slot j n d)) :
    Funnel.third x (slot j n d) ↔ x (slot j n d+1)=true := by
  let i := slot j n d
  have r (b : Bool) : run (put x (i+3) b) 5 i=choose (x (i+1)) (x (i+2)) b := by
    have z := (h.edit (i:=i+3) (by unfold i;omega) b).write.2
    change run (put x (i+3) b) 5 i=value (put x (i+3) b) i at z
    simpa [value,put] using z
  change Funnel.third x i ↔ x (i+1)=true
  rw [Funnel.third,r,r]
  cases e : x (i+1)
  · simp [choose]
  rw [show x (i+2)=false from g e]
  decide

theorem Armed.replace (h : Armed x j n d) (g : Guard x (slot j n d)) (b : Bool) :
    let y := writeSource x (slot j n d) b
    Armed y j n d ∧ Guard y (slot j n d) ∧ input y (slot j n d)=b := by
  let i := slot j n d
  change Armed (writeSource x i b) j n d ∧ Guard (writeSource x i b) i ∧
    input (writeSource x i b) i=b
  unfold writeSource
  cases e : x (i+1)
  · refine ⟨h.edit (i:=i+2) (by unfold i;omega) b,?_,?_⟩ <;>
      simp [Guard,input,source,encode,put,e]
  have r : x (i+2)=false := g e
  refine ⟨h.edit (i:=i+3) (by unfold i;omega) (!b),?_,?_⟩ <;>
    simp [Guard,input,source,encode,put,e,r]

def following (n d : Nat) := delay n+access n d

theorem Cleared.again (h : Cleared x j n d) :
    let y := run x (following n d)
    let i := slot (j+↑d) n d
    Armed y (j+↑d) n d ∧ y (i+1)=x (slot j n d) ∧ Guard y i ∧
    (third y i ↔ x (slot j n d)=true) := by
  obtain ⟨l,e⟩ := h.reload
  obtain ⟨u,r,g⟩ := l.access
  rw [following,run_add]
  exact ⟨u,r.trans e,g,(u.third g).trans (by rw [r,e])⟩

structure Outcome (x : Row) (j : Int) (n d : Nat) (b : Bool) : Prop where
  cleared : Cleared (run x 5) j n d
  record : run x 5 (slot j n d)=b
  reset : Ready (run x (5+delay n)) (j+↑d) n d
  home : run x (5+delay n) (j+↑d+1)=b
  armed : Armed (run x (5+following n d)) (j+↑d) n d
  selector : run x (5+following n d) (slot (j+↑d) n d+1)=b
  guard : Guard (run x (5+following n d)) (slot (j+↑d) n d)
  controls : third (run x (5+following n d)) (slot (j+↑d) n d) ↔ b=true

theorem Armed.outcome (h : Armed x j n d) (g : Guard x (slot j n d)) :
    Outcome x j n d (input x (slot j n d)) := by
  have a := h.write.1
  have e := h.write.2.trans g.value
  obtain ⟨l,u⟩ := a.reload
  obtain ⟨t,r,z,m⟩ := a.again
  rw [←run_add] at l u t r z m
  rw [e] at m
  exact ⟨a,e,l,u.trans e,t,r.trans e,z,m⟩

def Live (x : Row) (j : Int) (n d : Nat) : Prop :=
  let i := slot j n d
  Armed x j n d ∧ Guard x i ∧ (third x i ↔ x (i+1)=true) ∧
  Outcome x j n d (input x i) ∧ ∀ b : Bool,
    Outcome (writeSource x i b) j n d b ∧
    ∀ t : Nat, ∀ k>source i (x (i+1))+↑t, run (writeSource x i b) t k=run x t k

theorem Armed.live (h : Armed x j n d) (g : Guard x (slot j n d)) :
    Live x j n d := by
  refine ⟨h,g,h.third g,h.outcome g,?_⟩
  intro b
  obtain ⟨r,s,e⟩ := h.replace g b
  have u := r.outcome s
  rw [e] at u
  exact ⟨u,protects _ _ _⟩

theorem Outcome.next {b : Bool} (h : Outcome x j n d b) :
    Live (run x (5+following n d)) (j+↑d) n d :=
  h.armed.live h.guard

theorem Cleared.edit (h : Cleared x j n d) (b : Bool) :
    let y := put x (slot j n d) b
    let z := run y (following n d)
    let i := slot (j+↑d) n d
    Ready (run y (delay n)) (j+↑d) n d ∧ run y (delay n) (j+↑d+1)=b ∧
    Live z (j+↑d) n d ∧ z (i+1)=b ∧ (third z i ↔ b=true) ∧
    ∀ t : Nat, ∀ k>slot j n d+↑t, run y t k=run x t k := by
  have a : Cleared (put x (slot j n d) b) j n d :=
    Shuttle.edit h (by unfold slot;omega) b
  obtain ⟨u,r,g,s⟩ := a.again
  have e : put x (slot j n d) b (slot j n d)=b := by rw [put,if_pos rfl]
  rw [e] at s
  exact ⟨a.reload.1,a.reload.2.trans e,u.live g,r.trans e,s,protects _ _ _⟩

theorem Ready.live (h : Ready x j n d) :
    Live (run x (Funnel.access n d)) j n d := h.access.1.live h.access.2.2

theorem Ready.routing (h : Ready x j n d) :
    third (run x (Funnel.access n d)) (slot j n d) ↔ x (j+1)=true := by
  rw [h.access.1.third h.access.2.2,h.access.2.1]

end Rule30.Quad.Funnel
