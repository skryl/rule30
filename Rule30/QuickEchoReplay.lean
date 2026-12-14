import Rule30.QuickEchoToken
import Rule30.Locality

/-!
For an ordinary or edited execution, a later suffix cannot change
the detected labels within its cone. Every detected label then
enforces the same 24-tick computation, regardless of the suffix.
-/
namespace Rule30.Quick.Dispatch.Feed
open Return (Safe start)

variable {x : Nat} {y u : Row} {t : Nat} {p q v : Bool}

theorem recognized (r : Safe x) (m : (token p).fires (run (start x) t))
    (no : ∀ i, i<t → ∀ c, ¬(token c).fires (run (start x) i)) :
    First (start x) t p := by
  obtain ⟨i,rfl,e,rfl⟩ := (timing r _ _).mp m
  apply receipt r e
  intro j l
  apply Bool.eq_false_iff.mpr
  intro a
  exact no (5+8*j) (by omega) _ ((timing r _ _).mpr ⟨j,rfl,a,rfl⟩)

theorem edited (r : Safe x) (f : First (start x) t p) (v : Bool) :
    ∃ z, Safe z ∧ edit (start x) t v=start z := by
  obtain ⟨i,rfl,e,_⟩ := (timing r _ _).mp f.token
  have q := replace_ok r e v
  exact ⟨_,q.2,q.1⟩

theorem First.transfer (f : First y t p) (r : Safe x)
    (a : ∀ i : Int, i≤(t:Int)+8 → start x i=y i) : First (start x) t p := by
  have same (j : Nat) (l : j≤t) (b : Bool) :
      (Feed.token b).fires (run (start x) j) ↔ (Feed.token b).fires (run y j) := by
    apply forall_congr'
    intro i
    have h : i.val<15 := i.isLt
    have m : run (start x) j ((Feed.token b).start+↑i.val)=run y j ((Feed.token b).start+↑i.val) := by
      apply light_cone
      intro k _ hi
      change k≤ -6+↑i.val+↑j at hi
      exact a _ (by omega)
    rw [m]
  exact recognized r ((same t (by omega) _).mpr f.token)
    (fun i l c z => f.earlier _ l c ((same i (by omega) _).mp z))

def Pair (u : Row) (p q v : Bool) :=
  ∃ t d, 5≤t ∧ 5≤d ∧ t+3+d≤437 ∧ First u t p ∧ First (edit u t v) d q

theorem Pair.transfer (m : Pair y p q v) (r : Safe x)
    (a : ∀ i : Int, i≤445 → start x i=y i) : Pair (start x) p q v := by
  obtain ⟨l,d,lt,dt,bd,f,g⟩ := m
  have z := f.transfer r (fun i hi => a i (by omega))
  obtain ⟨k,h,e⟩ := edited r z v
  refine ⟨l,d,lt,dt,bd,z,?_⟩
  rw [e]
  apply g.transfer h
  intro i hi
  rw [←e,edit,edit,put,put]
  split
  · rfl
  exact light_cone (fun j _ hu => a _ (by omega))

def Consecutive (u : Row) (p q : Bool) :=
  ∃ t d, 5≤t ∧ t+8≤d ∧ d≤437 ∧ First u t p ∧ First (run u (t+3)) (d-(t+3)) q ∧
    ∀ i, i≤d → ∀ b, (token b).fires (run u i) ↔ (i=t ∧ b=p) ∨ (i=d ∧ b=q)

theorem single (u : Row) {b c : Bool} (h : (token b).fires u) (a : (token c).fires u) :
    b=c := by
  have e := ((Issue.fires _ _ _).mp ((fires _ _ _).mp h).1).2.2.1
  have f := ((Issue.fires _ _ _).mp ((fires _ _ _).mp a).1).2.2.1
  exact Bool.not_inj (e.symm.trans f)

theorem Pair.ordinary (m : Pair u p q p) : Consecutive u p q := by
  obtain ⟨i,j,il,jl,bd,f,g⟩ := m
  have e : edit u i p=run u (i+3) := by
    funext k
    rw [edit,put]
    split
    · next h => rw [h,f.latch]
    rfl
  rw [e] at g
  have l : (token q).fires (run u (i+3+j)) := by rw [run_add];exact g.token
  refine ⟨i,i+3+j,il,by omega,bd,f,by rw [Nat.add_sub_cancel_left];exact g,?_⟩
  intro t ht c
  constructor
  · intro a
    by_cases x : t=i
    · subst t;exact Or.inl ⟨rfl,single _ a f.token⟩
    by_cases y : t=i+3+j
    · subst t;exact Or.inr ⟨rfl,single _ a l⟩
    by_cases early : t<i
    · exact (f.earlier t early c a).elim
    by_cases mid : t<i+3
    · have z := ((Issue.fires _ _ _).mp ((fires _ _ _).mp a).1).1.1
      have right := (f.loop.again.2 (t-i) (by omega) (by omega)).mp
      have p0 := (Pace.positive (nand (!p) true)).1
      rw [←run_add,Nat.add_sub_of_le (by omega)] at right
      have := right z
      omega
    apply False.elim
    apply g.earlier (t-(i+3)) (by omega) c
    rw [←run_add,Nat.add_sub_of_le (by omega)]
    exact a
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact f.token
  exact l

end Rule30.Quick.Dispatch.Feed
