import Rule30.TransitDriftCell

/-!
An arbitrary walk between the two causal boundaries. The observation
path is the same for each input, without a clock or regularity
assumption on its turns. Crossing two adjacent rays suffices because
relative distance changes by at most two cells in one tick.
-/
namespace Rule30.Transit.Drift

structure Inside (r : Nat → Int) : Prop where
  walk : Walk r
  left : ∀ k : Int, ∃ t, k≤r t+t
  right : ∀ k : Int, ∃ t, r t-t≤k

theorem Route.inside {r : Nat → Int} {p : Nat} {d : Int} (h : Route r p d) :
    Inside r := by
  refine ⟨h.steps,?_,?_⟩
  · intro k
    obtain ⟨_,u⟩ := h.room 0 (k-r 0).toNat
    rw [Nat.zero_add] at u
    exact ⟨(k-r 0).toNat*p,by omega⟩
  intro k
  obtain ⟨u,_⟩ := h.room 0 (r 0-k).toNat
  rw [Nat.zero_add] at u
  exact ⟨(r 0-k).toNat*p,by omega⟩

def Sees (r : Nat → Int) (F : Row → Prop) (b : Bool) :=
  ∃ x, F x ∧ ∃ t, run x t (r t)=b

def Split (F : Row → Prop) (j : Int) :=
  ∃ x y, F x ∧ F y ∧ ∀ t, run x t (j+t)≠run y t (j+t)

variable {r : Nat → Int} {F : Row → Prop} {j a : Int} {x : Row}

theorem Split.both (f : Split F j) (b : Bool) (t : Nat) :
    ∃ x, F x ∧ run x t (j+t)=b := by
  obtain ⟨x,y,u,v,g⟩ := f
  by_cases z : run x t (j+t)=b
  · exact ⟨x,u,z⟩
  refine ⟨y,v,?_⟩
  have h := g t
  rw [Bool.eq_not_of_ne z] at h
  cases b <;> cases w : run y t (j+t) <;> simp_all

theorem Inside.cross (h : Inside r) (start : j-1≤r 0) :
    ∃ t, r t-t=j ∨ r t-t=j-1 := by
  obtain ⟨n,g⟩ := h.right j
  induction n with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    by_cases v : r n-n≤j
    · exact ih v
    have := h.walk n
    exact ⟨n+1,by omega⟩

theorem Inside.incoming (h : Inside r) (e : Center.Edge x a) (start : r 0<a) :
    ∃ t, run x t (r t)=true := by
  obtain ⟨n,g⟩ := h.left a
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases v : a≤r n+n
    · exact ih v
    have := h.walk n
    refine ⟨n+1,?_⟩
    by_cases z : r (n+1)=a-↑(n+1:Nat)
    · rw [z];exact (e.after _).1
    rw [run,step,localRule,(e.after n).2 _ (by omega),
      show r (n+1)=a-n by omega,(e.after n).1]
    rfl

theorem coverage (path : Inside r) (e : Center.Edge x a) (f : F x)
    (top : Split F j) (next : Split F (j-1))
    (center : a≤r 0 → r 0<j-1 → ∀ b, Sees r F b) (b : Bool) :
    Sees r F b := by
  by_cases z : j-1≤r 0
  · obtain ⟨t,h⟩ := path.cross z
    have u : Split F (r t-t) := by
      rcases h with h|h
      · rwa [h]
      rwa [h]
    obtain ⟨y,g,q⟩ := u.both b t
    rw [Int.sub_add_cancel] at q
    exact ⟨y,g,t,q⟩
  by_cases v : a≤r 0
  · exact center v (by omega) b
  cases b
  · exact ⟨x,f,0,e.2 _ (by omega)⟩
  exact ⟨x,f,path.incoming e (by omega)⟩

end Rule30.Transit.Drift
