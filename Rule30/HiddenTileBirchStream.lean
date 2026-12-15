import Rule30.HiddenTileBirchVeto

/-! An arbitrary finite list of two-command Queue jobs can be
monitored indefinitely. A single-site intervention at any of the
three genuine taps changes exactly the intended report train. -/
namespace Rule30.HiddenTile.Birch
open Reed (history)
open Mast (writing reading site)
variable {a b : Bool} {x : Row} {e f : Job} {d j : Nat} {es rs : List Job}

theorem unchanged (es fs : List Job) (rs : List Job) (t : Nat)
    (l : t<period*rs.length) :
    timeline (rs++es) t ↔ timeline (rs++fs) t := by
  induction rs generalizing t with
  | nil => simp at l
  | cons z rs ih =>
    rw [List.cons_append,List.cons_append,timeline,timeline]
    split
    · rfl
    rw [List.length_cons,Nat.mul_succ] at l
    exact ih _ (by omega)

theorem later (rs es : List Job) (t : Nat) :
    timeline (rs++es) (period*rs.length+t) ↔ timeline es t := by
  induction rs with
  | nil => simp
  | cons z rs ih =>
    rw [List.cons_append,List.length_cons,Nat.mul_succ,timeline,if_neg (by omega),
      show period*rs.length+period+t-period=period*rs.length+t by omega]
    exact ih

theorem global (s : State (rs++e::es) x)
    (h : ∀ t,detector.fires (history x (period*rs.length+d) j (period*rs.length+t)) ↔
      timeline (f::es) t) (t : Nat) :
    detector.fires (history x (period*rs.length+d) j t) ↔ timeline (rs++f::es) t := by
  by_cases p : t<period*rs.length
  · rw [history,if_pos (by omega),s.complete,unchanged (e::es) (f::es) rs t p]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  rw [h,later]

theorem vetoWriter (rs es : List Job) (a : Bool) (t : Nat) :
    detector.fires (history (board (rs++(a,true)::es))
      (period*rs.length+writing a) (site a) t) ↔ timeline (rs++(a,false)::es) t :=
  global (placed _) (placed _ |>.writer) t

theorem vetoGenerated (rs es : List Job) (a : Bool) (t : Nat) :
    detector.fires (history (board (rs++(a,true)::es))
      (period*rs.length+reading a) 849 t) ↔ timeline (rs++(a,false)::es) t :=
  global (placed _) (placed _ |>.generated) t

theorem vetoFirst (rs es : List Job) (b : Bool) (t : Nat) :
    detector.fires (history (board (rs++(true,b)::es))
      (period*rs.length) 77 t) ↔ timeline (rs++(false,b)::es) t :=
  global (d:=0) (placed _) (placed _ |>.initial) t

end Rule30.HiddenTile.Birch
