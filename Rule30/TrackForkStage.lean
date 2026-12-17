import Rule30.TrackForkLoad

/-! Earlier deleted slots stay blank at the two substitution times.
The two extension positions stay blank at every earlier boundary. -/
namespace Rule30.TrackFork
open TrackBrake
set_option Elab.async false
set_option maxHeartbeats 1500000

def field (d h : Nat) (b e q : Bool) : Row :=
  if d<h then seed b e q d else lane b (release h)

theorem exact_before (b : Bool) (h k : Nat) :
    pins (view (lane b (release h)) (clock k)) 0=single (pulse b h k) (phase k) := by
  by_cases l : k≤2*h+1
  · have v (j : Int) (a : 0≤j) := untouched b (release h) (clock k) j
      (by unfold release clock;omega) a
    rw [pulse,decide_eq_true l,Bool.and_true,← active (running b k)]
    unfold pins
    rw [v _ (by decide),v _ (by decide),v _ (by decide),v _ (by decide),v _ (by decide)]
  rw [pulse,decide_eq_false l,Bool.and_false]
  obtain ⟨r,rfl⟩ : ∃r,k=2*h+2+r := ⟨k-(2*h+2),by omega⟩
  exact dormant (cleared b h r)

theorem before (d h k : Nat) (b e q : Bool) (u : k≤2*d+2) :
    pins (view (field d h b e q) (clock k)) 0=single (pulse b h k) (phase k) := by
  rw [field]
  split
  · rename_i t
    rw [pulse,decide_eq_true (by omega),Bool.and_true,pins]
    have f := pristine d k b e q u
    rw [f _ (by decide) (by decide),f _ (by decide) (by decide),
      f _ (by decide) (by decide),f _ (by decide) (by decide),f _ (by decide) (by decide)]
    exact active (x:=digit (state b (phase k))) (fun _ _ => rfl)
  exact exact_before _ _ _

theorem clear20 {x : Row} {p : Bool} (g : Holds (back x) 56 (off p)) :
    Holds (back (view x 20)) 56 (off (!p)) := by
  rw [back_view,←repeat20]
  exact g.after _

theorem last (d h : Nat) (b e q : Bool) :
    let x := field d h b e q
    let a := b && decide (d<h)
    pins (view x (stop d+20)) 0=write a e ∧
    pins (view x (stop d+40)) 0=result a e q := by
  by_cases l : d<h
  · simp only [field,if_pos l,decide_eq_true l,Bool.and_true]
    exact local_pair _ _ _ _
  simp only [field,if_neg l,decide_eq_false l,Bool.and_false]
  have u := cleared b h (2*(d-h))
  rw [show 2*h+2+2*(d-h)=2*d+2 by omega] at u
  have p := clear20 u
  have r := clear20 p
  rw [←again] at p
  rw [←again,←again,show clock (2*d+2)+20+20=stop d+40 by unfold stop;omega] at r
  exact ⟨dormant p,dormant r⟩

def Covers (x : Row) (z : Int) (d h : Nat) (b e q : Bool) :=
  ∀ i : Int,-2*stop (d+1)≤i → i<40 → x (z+i)=field d h b e q i

variable {x : Row} {z : Int} {d h k t : Nat} {b e q : Bool}

theorem Covers.lift (c : Covers x z d h b e q) (l : t≤stop (d+1)) :
    observe x z t=pins (view (field d h b e q) t) 0 := by
  have v (j : Int) (a : 0≤j) (r : j<40) :
      view x t (z+j)=view (field d h b e q) t j :=
    cone (fun i u f => c i (by omega) (by omega))
  rw [bridge,pins,pins]
  rw [v _ (by decide) (by decide),v _ (by decide) (by decide),v _ (by decide) (by decide),
    v _ (by decide) (by decide),v _ (by decide) (by decide)]
  rfl

theorem Covers.early (c : Covers x z d h b e q) (l : k≤2*d+2) :
    observe x z (clock k)=single (pulse b h k) (phase k) := by
  rw [c.lift (by unfold stop clock;omega),before _ _ _ _ _ _ l]

theorem Covers.final (c : Covers x z d h b e q) :
    observe x z (stop d+20)=write (b && decide (d<h)) e ∧
    observe x z (stop d+40)=result (b && decide (d<h)) e q := by
  rw [c.lift (by unfold stop clock;omega),c.lift (t:=stop d+40) (by unfold stop clock;omega)]
  exact last _ _ _ _ _

end Rule30.TrackFork
