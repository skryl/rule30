import Rule30.HiddenTileAlderCode

/-! One flip of either the writer, the generated head or the
western operand changes exactly the report of the chosen job.
The comparison history includes every other tick. -/
namespace Rule30.HiddenTile.Alder
open Mast (writing reading site)
open Reed (history)

def change (x : Row) (k : Nat) (j : Int) (t : Nat) :=
  if t<k then run x t else run (Mast.flip (run x k) j) (t-k)

variable {a b d : Bool} {x y : Row} {e f : Job} {es rs : List Job} {v : Nat → Row}

theorem resume (x : Row) (p d t : Nat) (j : Int) :
    change x (p+d) j (p+t)=change (run x p) d j t := by
  simp only [change,Nat.add_lt_add_iff_left,Nat.add_sub_add_left,run_add]

theorem Trial.swap (r : Trial (run x) y b d) :
    Trial (change x 4849 (-2)) y b (!d) := by
  have h (u : Nat) :
      change x 4849 (-2) (4849+u)=run (Mast.flip (run x 4849) (-2)) u := by
    rw [change,if_neg (by omega),Nat.add_sub_cancel_left]
  have g := h 0
  rw [Nat.add_zero,run] at g
  refine ⟨?_,by rw [g];exact r.2.1.swap,by rw [g];exact r.2.2.1.swap,?_⟩
  · intro t l
    rw [change,if_pos l]
    exact r.1 _ l
  intro u
  rw [g,h]

theorem Trial.full (r : Trial v (chain es) b d) (a : Bool) (t : Nat) :
    detector.fires (v t) ↔ timeline ((a,b,d)::es) t := by
  rw [timeline]
  split
  · exact r.report (warm _) _ ‹_›
  rename_i g
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  have s : State es (v period) := r.next
  have h : v (period+j)=run (v period) j := by
    rw [period,Nat.add_assoc,r.2.2.2,r.2.2.2,run_add]
  rw [h,Nat.add_sub_cancel_left,s.complete]

theorem unchanged (es fs : List Job) (rs : List Job) (t : Nat) (l : t<period*rs.length) :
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

theorem replace {j : Int} {k : Nat} (s : State (rs++e::es) x)
    (h : Trial (change (run x (period*rs.length)) k j) (chain es) f.2.1 f.2.2) (t : Nat) :
    detector.fires (change x (period*rs.length+k) j t) ↔ timeline (rs++f::es) t := by
  by_cases p : t<period*rs.length
  · rw [change,if_pos (by omega),s.complete,unchanged (e::es) (f::es) rs t p]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  rw [resume,later]
  exact h.full f.1 u

theorem natural (x : Row) (k j : Nat) : change x k ↑j=history x k j := rfl

theorem Ready.checkedWriter (r : Ready x a true d y) :
    Trial (change x (writing a) ↑(site a)) y false d := by
  rw [natural]
  exact r.writer

theorem Ready.checkedChild (r : Ready x a true d y) :
    Trial (change x (reading a) 849) y false d := by
  rw [show (849:Int)=↑(849:Nat) by rfl,natural]
  exact r.child

theorem State.writer (s : State (rs++(a,true,d)::es) x) (t : Nat) :
    detector.fires (change x (period*rs.length+writing a) (site a) t) ↔
      timeline (rs++(a,false,d)::es) t := by
  have z : Ready (run x (period*rs.length)) a true d (chain es) := s.after.ready
  exact replace (e:=(a,true,d)) (f:=(a,false,d)) s z.checkedWriter t

theorem State.generated (s : State (rs++(a,true,d)::es) x) (t : Nat) :
    detector.fires (change x (period*rs.length+reading a) 849 t) ↔
      timeline (rs++(a,false,d)::es) t := by
  have z : Ready (run x (period*rs.length)) a true d (chain es) := s.after.ready
  exact replace (e:=(a,true,d)) (f:=(a,false,d)) s z.checkedChild t

theorem vetoWriter (rs es : List Job) (a d : Bool) (t : Nat) :
    detector.fires (change (board (rs++(a,true,d)::es))
      (period*rs.length+writing a) (site a) t) ↔ timeline (rs++(a,false,d)::es) t :=
  State.writer (rs:=rs) (es:=es) (a:=a) (d:=d) (placed _) t

theorem vetoGenerated (rs es : List Job) (a d : Bool) (t : Nat) :
    detector.fires (change (board (rs++(a,true,d)::es))
      (period*rs.length+reading a) 849 t) ↔ timeline (rs++(a,false,d)::es) t :=
  State.generated (rs:=rs) (es:=es) (a:=a) (d:=d) (placed _) t

theorem lateBit (rs es : List Job) (a b d : Bool) (t : Nat) :
    detector.fires (change (board (rs++(a,b,d)::es))
      (period*rs.length+4849) (-2) t) ↔ timeline (rs++(a,b,!d)::es) t :=
  replace (placed _) (placed _ |>.after.ready.trial.swap) t

end Rule30.HiddenTile.Alder
