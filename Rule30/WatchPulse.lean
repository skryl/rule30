import Rule30.WatchForcing

/-!
Certification of arbitrary finite command blocks. Agreement on a
sufficiently long initial segment transfers the absence of reports
and agreement on the output register to arbitrary upper data.
-/
namespace Rule30.Watched.Control.Store.Replay

def legal : List Nat → Nat → Bool
  | [],_ => true
  | p::ps,x => !x.testBit 0 && legal ps (act p x)

theorem cost (p : Nat) (ps : List Nat) :
    (plan (p::ps)).length=p+1+(plan ps).length := by
  simp [plan,op]
  omega

theorem charge (u v : List Nat) :
    (plan (u++v)).length=(plan u).length+(plan v).length := by simp [plan]

theorem execute (cs ps : List Nat) (x : Nat) (h : legal cs x=true) :
    Gap (launch (cs++ps) x) (plan cs).length (launch ps (feed (plan cs) x)) := by
  induction cs generalizing x with
  | nil => exact Gap.refl _
  | cons c cs ih =>
    simp only [legal,Bool.and_eq_true,Bool.not_eq_true'] at h
    rw [sequence,cost,List.cons_append]
    exact (jump (c::cs++ps) _ h.1).trans (ih _ h.2)

theorem transfer {x y n : Nat} (cs : List Nat) (h : Match x y (n+(plan cs).length)) :
    legal cs x=legal cs y ∧ Match (feed (plan cs) x) (feed (plan cs) y) n := by
  induction cs generalizing x y with
  | nil => exact ⟨rfl,h⟩
  | cons c cs ih =>
    rw [cost] at h
    have p : Match (act c x) (act c y) (n+(plan cs).length) := by
      apply act_match
      rw [show n+(plan cs).length+c+1=n+(c+1+(plan cs).length) by omega]
      exact h
    obtain ⟨a,b⟩ := ih p
    rw [legal,legal,h 0 (by omega),sequence,sequence,a]
    exact ⟨rfl,b⟩

theorem drop {x y n : Nat} (h : Match x y (n+1)) : Match (x >>> 1) (y >>> 1) n := by
  intro i hi
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  exact h _ (by omega)

def fits (x : Nat) (q : Bool) :=
  !x.testBit 0 && decide ((x >>> 1)%2^12∈zone) && (x.testBit 1==q)

theorem sound {x y : Nat} {q : Bool} (m : Match x y 13) (h : fits y q=true) :
    x.testBit 0=false ∧ Held (x >>> 1) q := by
  simp only [fits,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  refine ⟨(m 0 (by decide)).trans h.1.1,⟨?_,?_⟩⟩
  · unfold Locked
    rw [(drop (n:=12) m).clip]
    exact of_decide_eq_true h.1.2
  rw [Nat.testBit_shiftRight]
  exact (m 1 (by decide)).trans h.2

def out (cs : List Nat) (x : Nat) := feed (plan cs) x >>> 1

theorem restore {x y n : Nat} {q : Bool} (cs ps : List Nat) (b : 13≤n)
    (m : Match x y (n+(plan cs).length))
    (a : legal cs y=true) (f : fits (feed (plan cs) y) q=true) :
    Held (out cs x) q ∧
    Gap (launch (cs++ps) x) (plan cs).length (input ps (out cs x)) ∧
    Match (out cs x <<< 1) (feed (plan cs) y) n ∧ out cs x <<< 1=feed (plan cs) x := by
  obtain ⟨s,h⟩ := transfer cs m
  obtain ⟨u,v⟩ := sound (x:=feed (plan cs) x) (fun i hi => h i (by omega)) f
  have t : out cs x <<< 1=feed (plan cs) x := low u
  exact ⟨v,by rw [input,t];exact execute _ _ _ (s.trans a),by rw [t];exact h,t⟩

end Rule30.Watched.Control.Store.Replay
