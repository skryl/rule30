import Rule30.PentaTollRedirect
import Rule30.PentaTollContact

/-! Flipping one literal or keeping it leaves the same revision
of the truth tables and every remaining query in place. The
other registers are computed by the declared recurrence. -/
namespace Rule30.Penta.Toll.Binary
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {u : Feed} {d : Bool} {i j t : Nat} {a : Op} {v w : List Op}

def result (d : Bool) (v : List Op) (a : Op) (w : List Op) :=
  (v++flip a::w).foldl value d

def forward (u : Feed) (i : Nat) (d : Bool) : Nat → Bool
  | 0 => d
  | k+1 => (block u (i+1+k)).foldl value (forward u i d k)

def branch (u : Feed) (i : Nat) (d : Bool) : Nat → Two.Feedback.Five.State :=
  fun k => state (forward u i d k)

theorem go (u : Feed) (i : Nat) (d : Bool) : Runs (prog u) (i+1) (branch u i d) := by
  intro k
  rw [branch,branch,forward,←process]
  exact deviceCarries (cast (u (i+1+k))).val (cast (u (i+1+k))).property _

theorem lengths (g : block u i=v++a::w) : v.length+1+w.length=59 := by
  have q : (block u i).length=59 := (u i).property
  rw [g,List.length_append,List.length_cons] at q
  omega

theorem departAfter (g : block u i=v++a::w) (d : Bool) :
    let m := edge (board u d) i v.length
    Boarding (fixed (m (depart i))) (supply (prog u) (i+1))
      (state (result (reg u d i) v a w)) := by
  dsimp only
  have h := (alternative g d).endSlot
  unfold last at h
  have r := egress (y:=flight (supply (prog u) (i+1))) (triple h)
  rw [frame,more,more,List.length_cons] at r
  let m := edge (board u d) i v.length
  let c := 13*(13*(w.length+1)+12)+(78+65)
  let z := -6*(↑(13*(w.length+1)+12:Nat):Int)+(-33 + -33)
  have l := lengths g
  have e : drift (Fir.view (m (date i v.length)) (center v.length)) c z=fixed (m (depart i)) := by
    funext j
    unfold m
    rw [coordinate,Fir.view_run,Fir.view,fixed,Fir.view,
      show depart i=date i v.length+c by unfold depart date c;omega,
      edge.resumes _ (Nat.le_refl _)]
    rw [show center v.length+(z+j)= -4740+j by unfold center z;omega]
  rw [result,List.foldl_append,←e]
  exact r

theorem redirect (g : block u i=v++a::w) (d : Bool) :
    Redirect (board u d) (edge (board u d) i v.length) (prog u) (signal u d)
      i (date i v.length) (branch u i (result (reg u d i) v a w)) := by
  refine ⟨begins u d,runs u d,?_,?_,fun _ l _ => edge.resumes _ l _,departAfter g d,go u i _⟩
  · have l := lengths g
    unfold date depart
    omega
  intro j l
  rw [edge,if_pos l]

theorem edited (g : block u i=v++a::w) (d : Bool) (t : Nat) :
    let m := edge (board u d) i v.length
    let c := result (reg u d i) v a w
    (plate.fires (m t) ↔ ∃k,t=anchor k ∧
      (if k<i then reg u d (k+1) else forward u i c (k-i))=true) ∧
    (sparse m t ↔ plate.fires (m t)) ∧ (matchAt m t ↔ plate.fires (m t)) := by
  have h := redirect g d
  have b := h.spatial t
  refine ⟨?_,(h.screen.taps t).trans b.symm,(h.screen.vertical t).trans b.symm⟩
  rw [b]
  refine exists_congr (fun k => and_congr_right (fun _ => ?_))
  rw [redirected]
  split <;> exact marked _

end Rule30.Penta.Toll.Binary
