import Rule30.DoubleLiveCycleRelaySim

/-!
Changing a single direction write after a zero test gives an
opposite valid transfer at the next launch and every launch
thereafter. The two moving windows agree above the direction ray.
The stationary detector stays silent on both runs.
-/
namespace Rule30.Two.LiveCycle.Relay
open Ruler (frame front add)
open Double.Live (Train Fits detector detector_probe probe)

def flip (x : Row) (k : Int) : Row := fun j => x j ^^ decide (j=k)

theorem flipped (x : Row) (k : Int) : Rightmost (flip x k) x k := by
  constructor
  · rw [flip,decide_eq_true rfl]
    cases x k <;> decide
  intro j h
  rw [flip,decide_eq_false (by omega),Bool.xor_false]

variable {n s : Nat} {o : Bool} {x y : Row} {r : Int}

theorem Arm.redirect (h : Arm n o s x) (a : Rightmost y x (tap n)) :
    Arm n (!o) s y := by
  refine ⟨h.lo,h.hi,?_,fun i g => (a.2 i g).trans (h.high i g)⟩
  have e := a.1
  rw [h.dir] at e
  exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ e

theorem Arm.reroute (h : Arm n o (last n) x) (a : Rightmost y (frame x 1) (tap n)) :
    let z := frame y (gap n-1)
    Arm n o (first n) z ∧ Rightmost z (frame x (gap n)) (tap n) := by
  have b := bounds n
  have t : 1+(gap n-1)=gap n := by unfold gap;omega
  have e := front a (gap n-1)
  rw [←add,t] at e
  exact ⟨by simpa only [Bool.not_not] using h.turn.redirect e,e⟩

theorem quiet_edit {b c : Train} (f : Fits x b c) (q : Quiet x) (t : Nat)
    (a : ∀ j≤65, y j=run x t j) : Quiet y := by
  let k := (64-t%64)%64
  let m := (t+k)/64
  have l : k<64 := by unfold k;omega
  have e : t+k=64*m := by unfold m k;omega
  have g : Fits (run y k) (Double.Live.drop b m) (Double.Live.drop c m) := by
    intro i
    have z : run y k (-↑i)=run (run x t) k (-↑i) :=
      light_cone (fun j _ hi => a j (by omega))
    rw [z,←run_add,e];exact f.after m i
  intro u hit
  by_cases d : u<k
  · have z (i : Int) (hi : i≤2) : run y u i=run x (t+u) i := by
      rw [run_add];exact light_cone (fun j _ hj => a j (by omega))
    have h := detector_probe hit
    rw [probe,z _ (by decide),z _ (by decide),z _ (by decide),z _ (by decide)] at h
    exact q _ ((f.event _ _).mpr ((f.probe_iff _ _).mp h))
  obtain ⟨j,rfl⟩ : ∃ j, u=k+j := ⟨u-k,by omega⟩
  rw [run_add,g.event,← (f.after m).event,← run_add] at hit
  exact q _ hit

def redirected (x : Row) (r : Int) (n : Nat) :=
  run (flip (run x 1) (r+1+tap n)) (gap n-1)

theorem redirect {b c : Train} (f : Fits x b c) (q : Quiet x) {t : Nat}
    (h : Arm n o (last n) (view (run x t) r)) (z : 65<r+1+tap n) (p : n%2=1) :
    let y := redirected (run x t) r n
    let v := view y (r+↑(gap n))
    let w := view (run x (t+gap n)) (r+↑(gap n))
    Arm n (!o) (first n) w ∧ Arm n o (first n) v ∧ Rightmost v w (tap n) ∧
      Rel (state n o (first n)) y ∧ Rel (state n (!o) (first n)) (run x (t+gap n)) ∧
      ∀ k, Arm n o (first n) (frame v (period n*(2*k))) ∧
        Arm n (!o) (first n) (frame w (period n*(2*k))) := by
  let u := run x t
  let a := flip (run u 1) (r+1+tap n)
  have bnd := bounds n
  have d : 1+(gap n-1)=gap n := by unfold gap;omega
  have b : Rightmost (view a (r+1)) (frame (view u r) 1) (tap n) := by
    rw [←translate,Int.natCast_one]
    exact ⟨(flipped _ _).1,fun i g => (flipped _ _).2 _ (by omega)⟩
  obtain ⟨g,m⟩ := h.reroute b
  have l : Quiet a := by
    apply quiet_edit f q (t+1)
    intro j w
    rw [run_add]
    exact show flip (run u 1) (r+1+tap n) j=run u 1 j by
      rw [flip,decide_eq_false (by omega),Bool.xor_false]
  have v : view (redirected u r n) (r+↑(gap n))=frame (view a (r+1)) (gap n-1) := by
    rw [←translate,show r+1+↑(gap n-1:Nat)=r+↑(gap n) by omega]
    rfl
  have w : view (run x (t+gap n)) (r+↑(gap n))=frame (view u r) (gap n) := by
    rw [run_add,translate]
  dsimp only
  rw [w,v]
  refine ⟨h.turn,g,m,.move (r:=r+↑(gap n)) p ?_ (l.after _),
    .move (r:=r+↑(gap n)) p ?_ (q.after _),fun k => ⟨g.repeat k,h.turn.repeat k⟩⟩
  · rw [v];exact g
  rw [w];exact h.turn

end Rule30.Two.LiveCycle.Relay
