import Rule30.LampLagRun
import Rule30.LampRenewLower

/-!
Bounds for the separate one-site comparison, not for the alarm.
A rule naming one of sites one through four must see at least eleven
sites of the initial row if its taps are fixed in advance. The tree
uses at most seven of its eleven taps along any one branch.
-/
namespace Rule30.Quick.LampLag

open LampLoop (alter alter_row)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

abbrev Candidate (x : Nat) : Prop := Pace.Active x ∧ triple x=true

def Chooses (f : Row → Fin 4) :=
  ∀ x, Candidate x → Quiet (alter (1+↑(f (row x)).val) (row x))

def Reads (s : List Int) (f : Row → Fin 4) :=
  ∀ u v : Row, (∀ i∈s, u i=v i) → f u=f v

def Plan.within (s : List Int) : Plan → Bool
| .choose _ => true
| .ask bit yes no => decide ((1:Int)+↑bit∈s) && within s yes && within s no

def sites : List Int := [3,4,5,6,7,8,9,10,11,12,13]

variable {s : List Int} {f : Row → Fin 4}

theorem Plan.reads (d : Plan) (h : d.within s=true) : Reads s (fun u => d.find u) := by
  intro u v p
  dsimp only
  induction d with
  | choose _ => rfl
  | ask bit yes no a b =>
    rw [within,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [find,find,p _ h.1.1,a h.1.2,b h.2]

theorem reads : Reads sites locate := plan.reads (by decide +kernel)

theorem chosen : Chooses locate := fun _ a => (delay a.1 a.2).compare.silent

private def single (i : Fin 4) := match i with
| 0 => 2531
| 1 => 63
| 2 => 303
| _ => 3875

/-- Each site in the set of four is the sole successful choice
on some input. This statement concerns the four permitted sites. -/
theorem necessary (h : Chooses f) (i : Fin 4) :
    ∃ x, Candidate x ∧ f (row x)=i := by
  have e : ∀ k : Fin 4, Candidate (single k) ∧
      ∀ j : Fin 4, works (single k) j=true → j=k := by decide +kernel
  obtain ⟨p,q⟩ := e i
  exact ⟨_,p,q _ ((works_iff p.1 _).mpr (h _ p))⟩

/-- Three rows have no common valid choice. The second and third
change one specified site each. The indices may coincide. -/
private abbrev Conflict (x i j : Nat) :=
  let y := x ^^^ 2^i
  let z := x ^^^ 2^j
  Candidate x ∧ Candidate y ∧ Candidate z ∧
    ∀ k : Fin 4, works x k=true → works y k=true → works z k=true → False

private theorem invisible (r : Reads s f) (x i : Nat) (e : (1:Int)+↑i∉s) :
    f (row x)=f (row (x ^^^ 2^i)) := by
  rw [←alter_row]
  exact r _ _ (fun j l => (if_neg (show j≠1+↑i from fun q => e (q ▸ l))).symm)

private theorem clash (h : Chooses f) (r : Reads s f) (x i j : Nat) (e : Conflict x i j) :
    (1:Int)+↑i∈s ∨ (1:Int)+↑j∈s := by
  by_cases l : (1:Int)+↑i∈s
  · exact Or.inl l
  by_cases m : (1:Int)+↑j∈s
  · exact Or.inr m
  obtain ⟨a,b,c,d⟩ := e
  have u := (works_iff b.1 _).mpr (h _ b)
  have v := (works_iff c.1 _).mpr (h _ c)
  rw [←invisible r x i l] at u
  rw [←invisible r x j m] at v
  exact (d _ ((works_iff a.1 _).mpr (h _ a)) u v).elim

/-- Seven sites are mandatory. At most one of 3,11,12,13,14 may
be missing, even if all other sites are available. -/
theorem needed (h : Chooses f) (r : Reads s f) :
    (4:Int)∈s ∧ 5∈s ∧ 6∈s ∧ 7∈s ∧ 8∈s ∧ 9∈s ∧ 10∈s ∧
    (3∈s ∨ 11∈s) ∧ (3∈s ∨ 12∈s) ∧ (3∈s ∨ 13∈s) ∧ (3∈s ∨ 14∈s) ∧
    (11∈s ∨ 12∈s) ∧ (11∈s ∨ 13∈s) ∧ (11∈s ∨ 14∈s) ∧
    (12∈s ∨ 13∈s) ∧ (12∈s ∨ 14∈s) ∧ (13∈s ∨ 14∈s) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Or.elim (clash h r 2231 3 3 (by decide +kernel)) id id
  · exact Or.elim (clash h r 4047 4 4 (by decide +kernel)) id id
  · exact Or.elim (clash h r 1219 5 5 (by decide +kernel)) id id
  · exact Or.elim (clash h r 575 6 6 (by decide +kernel)) id id
  · exact Or.elim (clash h r 355 7 7 (by decide +kernel)) id id
  · exact Or.elim (clash h r 227 8 8 (by decide +kernel)) id id
  · exact Or.elim (clash h r 227 9 9 (by decide +kernel)) id id
  · exact clash h r 1251 2 10 (by decide +kernel)
  · exact clash h r 2403 2 11 (by decide +kernel)
  · exact clash h r 3939 2 12 (by decide +kernel)
  · exact clash h r 3939 2 13 (by decide +kernel)
  · exact clash h r 1891 10 11 (by decide +kernel)
  · exact clash h r 227 10 12 (by decide +kernel)
  · exact clash h r 3939 10 13 (by decide +kernel)
  · exact clash h r 3939 11 12 (by decide +kernel)
  · exact clash h r 3939 11 13 (by decide +kernel)
  · exact clash h r 227 12 13 (by decide +kernel)

theorem minimum (h : Chooses f) (r : Reads s f) : 11≤s.length := by
  obtain ⟨a,b,c,d,e,g,k,t,u,v,w,i,j,l,m,n,p⟩ := needed h r
  have count : ∀ x y z q : Int, x∈s → y∈s → z∈s → q∈s →
      [4,5,6,7,8,9,10,x,y,z,q].Nodup → 11≤s.length := by
    intro x y z q ax ay az aq nd
    apply LampRenew.size _ s nd
    intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  by_cases x : (3:Int)∈s
  · by_cases y : (11:Int)∈s
    · by_cases z : (12:Int)∈s
      · rcases p with q|q
        · exact count _ _ _ _ x y z q (by decide)
        exact count _ _ _ _ x y z q (by decide)
      exact count _ _ _ _ x y (m.resolve_left z) (n.resolve_left z) (by decide)
    exact count _ _ _ _ x (i.resolve_left y) (j.resolve_left y) (l.resolve_left y) (by decide)
  exact count _ _ _ _ (t.resolve_left x) (u.resolve_left x) (v.resolve_left x)
    (w.resolve_left x) (by decide)

theorem prefixBound (h : Chooses f) (r : Reads s f) (k : Int) (l : ∀ i∈s, i≤k) : 13≤k := by
  rcases (needed h r).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with a|b
  · exact l _ a
  have := l _ b
  omega

end Rule30.Quick.LampLag
