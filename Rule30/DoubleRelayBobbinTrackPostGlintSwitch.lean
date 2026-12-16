import Rule30.DoubleRelayBobbinTrackPostGlintGate

/-! The live NAND decides which of two dates will be first. A
one-cell diagnostic flip interchanges those dates. In both cases
the same five sites keep reporting after arbitrary restarts. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Gate
set_option Elab.async false

def movie (x : Row) (n : Nat) (u : Bool) (t : Nat) :=
  if t<11 then run x t else run (patch x n u) (t-11)
def test (x : Row) (n : Nat) (u : Bool) (t : Nat) :=
  !valid (sample (movie x n u t))
def flip (x : Row) (n : Nat) := test x n (!(run x 11 (point n-4)))
def date (n : Nat) (u : Bool) := 26+28*n+7*u.toNat

structure Reports (f : Nat → Bool) (d : Nat) : Prop where
  before : ∀t<d,f t=false
  first : f d=true
  again : ∀r≥d,∃t,r≤t ∧ t+d≤2*r+27 ∧ f t=true

theorem Reports.restart {f d} (h : Reports f d) (r : Nat) : ∃t,r≤t ∧ f t=true := by
  by_cases a : d≤r
  · obtain ⟨t,l,_,e⟩ := h.again r a
    exact ⟨t,l,e⟩
  exact ⟨d,by omega,h.first⟩

variable {x : Row} {n : Nat} {a b : Bool}

theorem actual (x : Row) (n : Nat) : test x n (run x 11 (point n-4))=alarm x := by
  have e : patch x n (run x 11 (point n-4))=run x 11 := by
    funext j
    unfold patch
    split
    · rename_i g
      rw [g]
    rfl
  funext t
  unfold test movie
  split
  · rfl
  rw [e,←run_add,show 11+(t-11)=t by omega]
  rfl

theorem prior (x : Row) (n : Nat) (u : Bool) {t : Nat} (l : t<14) :
    test x n u t=alarm x t := by
  have q : sample (movie x n u t)=sample (run x t) := by
    unfold movie
    split
    · rfl
    rename_i a
    apply select
    intro j p
    have e : run x t=run (run x 11) (t-11) := by
      rw [←run_add,show 11+(t-11)=t by omega]
    rw [e]
    apply light_cone
    intro i _ g
    rw [patch,if_neg (by unfold point;omega)]
  rw [test,q]
  rfl

theorem later (x : Row) (n : Nat) (u : Bool) (t : Nat) :
    test x n u (14+t)=alarm (send x n u) t := by
  rw [test,movie,if_neg (by omega),show 14+t-11=3+t by omega,run_add]
  rfl

theorem route (h : Input x n a b) (u : Bool) (on : (a || b || !u)=true) :
    Reports (test x n u) (date n u) := by
  have c := release h u on
  have q : date n u=14+delay n u := by unfold date delay;omega
  rw [q]
  constructor
  · intro t l
    by_cases p : t<14
    · rw [prior _ _ _ p,start h _ p]
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt p)
    rw [later,early c (by omega) (by omega)]
  · rw [later,hit c]
  intro r l
  obtain ⟨t,w,z,e⟩ := again c (r:=r-14) (by omega)
  exact ⟨14+t,by omega,by omega,by rw [later,e]⟩

theorem diagnose (h : Input x n a b) (on : (a || b)=true) :
    Reports (alarm x) (date n (!(a && b))) ∧ Reports (flip x n) (date n (a && b)) := by
  rw [←actual x n,flip,live h,Bool.not_not]
  exact ⟨route h _ (by simp [on]),route h _ (by simp [on])⟩

/-- With both switches idle and no other inputs, changing the
generated cell alone converts perpetual silence to a recurring alarm. -/
theorem inject (n : Nat) : Reports (flip base n) (26+28*n) := by
  have h : Input base n false false := by
    intro j _
    split
    · rename_i e
      rw [e,same (j:=4) (by unfold point;omega)]
      decide
    split
    · rename_i e
      rw [e,same (j:=5) (by unfold point;omega)]
      decide
    rfl
  rw [flip,live h]
  exact route h false rfl

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Gate
