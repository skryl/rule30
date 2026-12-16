import Rule30.FlareDockContact
import Rule30.Front

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

def void : Row := fun _ => false

variable {m n i j t u : Nat} {v w : Bool}

theorem tip (m t : Nat) (v : Bool) :
    Rightmost (run (launch m v) t) void (point (slot m)+109+↑t) := by
  have f : Rightmost (launch m v) void (point (slot m)+109) := by
    constructor
    · have z := (shield m).2
      change shore m (edge m+7)=true at z
      rw [distance,show point (slot m)+102+7=point (slot m)+109 by omega] at z
      rw [launch,if_neg (by omega),z]
      change true ≠ false
      decide
    intro q h
    rw [launch,if_neg (by omega),shore,distance,if_neg (by omega),if_neg (by omega)]
    rfl
  have b (r : Nat) : run void r=void := by
    induction r with
    | zero => rfl
    | succ r ih => rw [run,ih];rfl
  simpa only [b] using f.after t

theorem coincide (e : run (launch m v) t=run (launch n w) u) :
    1144*m+t=1144*n+u := by
  have h := tip m t v
  rw [e] at h
  have z := h.unique (tip n u w)
  unfold point base slot at z
  omega

theorem separate (a : v=true → i≤slot m) (b : w=true → j≤slot n)
    (e : bank m v i=bank n w j) : m=n ∧ v=w ∧ i=j := by
  have h := profile m i v a
  rw [e] at h
  obtain ⟨r,rfl⟩ := h.unique (profile n j w b)
  have z := coincide e
  unfold tickAt at z
  cases v <;> simp [rank,slot] at a b r ⊢ <;> omega

/-- No two live histories intersect, even at different ordinary
ticks. Includes the row at which a terminating queue empties. -/
theorem disjoint (a : v=true → t≤tickAt (slot m)) (b : w=true → u≤tickAt (slot n))
    (e : run (launch m v) t=run (launch n w) u) : m=n ∧ v=w ∧ t=u := by
  let r := (t+571)/572
  let s := (u+571)/572
  have z := coincide e
  have g : bank m v r=bank n w s := by
    have f := congrArg (fun x => run x (tickAt r-t)) e
    dsimp only at f
    rw [←run_add,←run_add,
      show t+(tickAt r-t)=tickAt r by unfold tickAt r;omega,
      show u+(tickAt r-t)=tickAt s by unfold tickAt r s;omega] at f
    exact f
  obtain ⟨rfl,rfl,_⟩ := separate (fun h => by have := a h;unfold r;unfold tickAt at *;omega)
    (fun h => by have := b h;unfold s;unfold tickAt at *;omega) g
  exact ⟨rfl,rfl,by omega⟩

/-- A semantic uniqueness theorem on whole rows. No search for
the far right edge is used by the moving port or either detector. -/
theorem Track.faithful {x : Row} {c d : Cfg} {p q : Int}
    (a : Track c x i p) (b : Track d x j q) : c=d ∧ i=j ∧ p=q := by
  obtain ⟨m,v,_,l,rfl,rfl,rfl⟩ := a
  obtain ⟨n,w,_,u,rfl,e,rfl⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := separate l u e
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
