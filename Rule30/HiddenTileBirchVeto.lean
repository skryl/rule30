import Rule30.HiddenTileBirchHold

/-! Each marked launch can be suppressed separately, with the
resulting detector history fixed for all time. -/
namespace Rule30.HiddenTile.Birch
open Reed (history)
open Mast (writing reading site)
variable {a b : Bool} {x : Row} {d j n : Nat} {es rs : List Job}

theorem Ready.veto (r : Ready x a true (chain es)) (l : d≤4225)
    (v : Reed.veto a (Reed.seed a true) d j n=true)
    (f : a=true → Keeps d j) :
    Preserves x d j es (first a) := by
  have q := edited l v (ordinary a true)
  have u := Reed.erased_of_veto l v
  apply r.transfer (by omega) q
  · intro t
    constructor
    · intro g
      obtain ⟨z,k,p,e⟩ := Reed.early_iff.mp ((u.1 t).mp (narrow g))
      by_cases h : k≤273
      · exact ⟨z,k,h,e⟩
      rw [show t=4111 by omega] at g
      exact (blocked ((q 4111 1).trans (by decide +kernel)) g).elim
    rintro ⟨rfl,k,p,rfl⟩
    exact retained (f rfl) p
  rintro t ⟨_,k,h,g⟩
  omega

theorem Ready.writer (r : Ready x a true (chain es)) :
    Preserves x (writing a) (site a) es (first a) :=
  r.veto (by cases a <;> decide) (Reed.writerCheck a) (by rintro rfl;exact keepWrite)

theorem Ready.generated (r : Ready x a true (chain es)) :
    Preserves x (reading a) 849 es (first a) :=
  r.veto (by cases a <;> decide) (Reed.childCheck a) (by rintro rfl;exact childHot)

theorem Ready.firstOff (r : Ready x true false (chain es)) :
    Preserves x 0 77 es (fun _ => False) := by
  have q := edited (by decide) Reed.firstCheck (ordinary true false)
  apply r.transfer (by decide) q
  · intro t
    refine iff_of_false ?_ id
    intro g
    exact Bool.false_ne_true (Reed.early_iff.mp ((Reed.first.1 t).mp (narrow g))).1
  exact fun _ g => g.elim

theorem Ready.firstOn (r : Ready x true true (chain es)) :
    Preserves x 0 77 es (hit false true) := by
  have g : Ready (Mast.altered x 0 77) false true (chain es) := by
    intro i hi
    rw [Mast.altered,run,Mast.flip,r _ hi,plant,plant]
    by_cases p : i< -4712
    · rw [if_pos p,if_pos p,if_neg (by omega)]
    rw [if_neg p,if_neg p]
    exact congrFun Reed.firstBit i
  have z : State es (history x 0 77 period) := g.next
  refine ⟨fun t l => ?_,z,?_⟩
  · rw [history,if_neg (by omega),Nat.sub_zero]
    exact g.reports (warm es) _ l
  intro t
  rw [editResume _ _ _ _ _ (by omega)]
  exact z.complete _

theorem localEdit (x : Row) (p d j t : Nat) :
    history x (p+d) j (p+t)=history (run x p) d j t := by
  simp only [history,Nat.add_lt_add_iff_left,Nat.add_sub_add_left,Mast.altered,run_add]

theorem Preserves.result {P : Nat → Prop} (h : Preserves x d j es P)
    (e : ∀ t,t<period → (P t ↔ hit a b t)) (t : Nat) :
    detector.fires (history x d j t) ↔ timeline ((a,b)::es) t := by
  rw [timeline]
  split
  · exact (h.1 t ‹_›).trans (e t ‹_›)
  rename_i g
  conv => lhs;rw [show t=period+(t-period) by omega]
  exact h.2.2 _

theorem prior (s : State (rs++(a,b)::es) x) (d j t : Nat) (l : t<period*rs.length) :
    detector.fires (history x (period*rs.length+d) j t) ↔ timeline (rs++(a,b)::es) t := by
  rw [history,if_pos (by omega)]
  exact s.complete t

theorem State.writer (s : State (rs++(a,true)::es) x) (t : Nat) :
    detector.fires (history x (period*rs.length+writing a) (site a) (period*rs.length+t)) ↔
      timeline ((a,false)::es) t := by
  rw [localEdit]
  apply s.after.ready.writer.result
  intro u _
  simp only [hit,second,Bool.false_eq_true,false_and,or_false]
  exact (and_iff_right_of_imp (by rintro ⟨_,k,p,g⟩;omega)).symm

theorem State.generated (s : State (rs++(a,true)::es) x) (t : Nat) :
    detector.fires (history x (period*rs.length+reading a) 849 (period*rs.length+t)) ↔
      timeline ((a,false)::es) t := by
  rw [localEdit]
  apply s.after.ready.generated.result
  intro u _
  simp only [hit,second,Bool.false_eq_true,false_and,or_false]
  exact (and_iff_right_of_imp (by rintro ⟨_,k,p,g⟩;omega)).symm

theorem State.initial (s : State (rs++(true,b)::es) x) (t : Nat) :
    detector.fires (history x (period*rs.length) 77 (period*rs.length+t)) ↔
      timeline ((false,b)::es) t := by
  have z := localEdit x (period*rs.length) 0 77 t
  rw [Nat.add_zero] at z
  rw [z]
  cases b
  · apply s.after.ready.firstOff.result
    intro u _
    simp [hit,first,second]
  exact s.after.ready.firstOn.result (fun _ _ => Iff.rfl) t

end Rule30.HiddenTile.Birch
