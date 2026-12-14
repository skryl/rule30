import Rule30.QuickLibraryRankDevice

/-!
Two consecutive selected writes control the following scan. Compare
them with the writes in visits six and seven. A mismatch in the first
member stops at ray r−1. Otherwise a mismatch in the second stops at
r−2. Agreement on both lets the comparison pass both addresses.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier

def earlier (x : Row) (j r : Int) (n : Nat) (p : Plan) (m : Nat) :=
  result (row x j r n (2*m)) r p

def later (x : Row) (j r : Int) (n : Nat) (p : Plan) (m : Nat) :=
  result (row x j r n (2*m+1)) r p

def meeting (x : Row) (j r : Int) (n : Nat) (p : Plan) (s : Keys) (m : Nat) :=
  moving (row x j r n (2*m+1)) (pairAt p s false)

def launch (x : Row) (n m : Nat) := Courier.visit x n (2*m+2)

variable {x y : Row} {j r : Int} {n : Nat} {p : Plan} {s : Keys}

theorem Device.meet (g : Device x j r n p s) (e : Upper (r-1) y x) (m : Nat) :
    Pair (meeting y j r n p s m) r false (earlier y j r n p m) (later y j r n p m) := by
  have u := (g.runs y (prior e)).pair (2*m)
  dsimp only at u
  rw [g.advance e] at u
  exact u

theorem invariant (e : Upper r x y) (u : Nat) :
    moving x u r=moving y u r ↔ x r=y r := by
  constructor
  · intro h
    by_cases k : x r=y r
    · exact k
    have d : Rightmost x y r := ⟨k,e⟩
    exact False.elim ((d.after u).1 h)
  intro h
  exact above (r:=r-1) (fun i hi => by
    by_cases f : i=r
    · rw [f,h]
    exact e _ (by omega)) u r (by omega)

theorem shift (e : Upper r x y) (u v : Nat) :
    moving x u r=moving y u r ↔ moving x v r=moving y v r :=
  (invariant e u).trans (invariant e v).symm

theorem lower (e : Upper r x y) (h : x r=y r) : Upper (r-1) x y := by
  intro i hi
  by_cases f : i=r
  · rw [f,h]
  exact e _ (by omega)

theorem Device.reference (g : Device x j r n p s) :
    Upper (r-3) (launch x n 3) x := by
  obtain ⟨i,l,b,h⟩ := g.source
  subst x
  have a := (hit g.aligned i l b g.large 3 0).1
  have z := descent g.aligned i l b g.large 3
  rw [g.index]
  intro k hk
  exact (a.2 k (by omega)).symm

theorem Device.shared (g : Device x j r n p s) (e : Upper (r-1) y x) (m : Nat) :
    Upper (r-1) (Courier.visit y n (2*m+1)) (Courier.visit x n 7) := by
  have z : Upper (r-1) x x := fun _ _ => rfl
  apply lower
  · exact fun k hk => (g.high e _ k hk).trans (g.high z _ k hk).symm
  have bit (q : Nat) : Courier.visit x n (2*q+1) r=(!x r) := by
    have a := (odd g.flip q).1
    cases e : x r <;> cases b : Courier.visit x n (2*q+1) r <;> simp [e,b] at a ⊢
  have w : Courier.visit y n (2*m+1) r=Courier.visit x n (2*m+1) r := above e _ _ (by omega)
  rw [w,bit,bit 3]

private theorem from_previous (x : Row) (n m : Nat) :
    launch x n m=moving (Courier.visit x n (2*m+1)) (periodAt n) := by
  rw [launch,Courier.visit,Courier.visit,←moving_add,
    show (2*m+2)*periodAt n=(2*m+1)*periodAt n+periodAt n from Nat.succ_mul _ _]

private theorem together (x : Row) (j r : Int) (n : Nat) (p : Plan) (s : Keys) (m : Nat) :
    meeting x j r n p s m=
    moving (Courier.visit x n (2*m+1)) (contact j r+pairAt p s false) := by
  rw [meeting,row,Rank.front,←moving_add]

theorem Device.first_key (g : Device x j r n p s) (e : Upper (r-1) y x) (m : Nat) :
    launch y n m (r-1)=x (r-1) ↔ earlier y j r n p m=earlier x j r n p 3 := by
  have z : Upper (r-1) x x := fun _ _ => rfl
  rw [←(g.meet e m).old,←(g.meet z 3).old,←g.reference (r-1) (by omega),
    from_previous,from_previous,together,together]
  exact shift (g.shared e m) _ _

theorem Device.second_key (g : Device x j r n p s) (e : Upper (r-1) y x) (m : Nat)
    (first : earlier y j r n p m=earlier x j r n p 3) :
    launch y n m (r-2)=x (r-2) ↔ later y j r n p m=later x j r n p 3 := by
  have z : Upper (r-1) x x := fun _ _ => rfl
  have a := (g.first_key e m).mpr first
  rw [←g.reference (r-1) (by omega),from_previous,from_previous] at a
  have h := lower (g.shared e m) ((invariant (g.shared e m) _).mp a)
  rw [show r-1-1=r-2 by omega] at h
  rw [←(g.meet e m).fresh,←(g.meet z 3).fresh,←g.reference (r-2) (by omega),
    from_previous,from_previous,together,together]
  exact shift h _ _

theorem Device.control (g : Device x j r n p s) (e : Upper (r-1) y x) (m : Nat) :
    let v := launch y n m
    let c := earlier y j r n p m
    let d := later y j r n p m
    let u := earlier x j r n p 3
    let w := later x j r n p 3
    (c≠u → Rightmost x v (r-1) ∧ First v j (r-1)) ∧
    (c=u → d≠w → Rightmost x v (r-2) ∧ First v j (r-2)) ∧
    (c=u → d=w → Upper (r-3) v x) := by
  intro v c d u w
  have reference : Upper (r-1) v x := by
    unfold v launch
    rw [show 2*m+2=2*(m+1) by omega]
    exact g.even e _
  have k : v (r-1)=x (r-1) ↔ c=u := g.first_key e m
  have z (h : c=u) : Upper (r-2) v x := by
    rw [show r-2=r-1-1 by omega]
    exact lower reference (k.mpr h)
  have test (i : Int) (le : i≤r) (a : v i≠x i) (b : Upper i v x) :
      Rightmost x v i ∧ First v j i := by
    have t : Rightmost x v i := ⟨Ne.symm a,fun m hm => (b m hm).symm⟩
    obtain ⟨u,v,w,h⟩ := g.source
    have := g.endAt
    exact ⟨t,detect g.aligned (by omega) (h ▸ t : Rightmost (Courier.seed j u v w) _ i)⟩
  refine ⟨fun f => test _ (by omega) (fun a => f (k.mp a)) reference,
    fun f h => test _ (by omega) (fun a => h ((g.second_key e m f).mp a)) (z f),?_⟩
  intro f h
  rw [show r-3=r-2-1 by omega]
  exact lower (z f) ((g.second_key e m f).mpr h)

end Rule30.Quick.Seven.Library.Rank
