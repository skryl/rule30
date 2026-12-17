import Rule30.BobbinTritAlphabet

/-! The one-bit ambiguity is exact in the entire four-block
alphabet. At a common sweep, turning one high into a low while
remaining in this alphabet necessarily changes a Z into a Y.
The lengths can never coincide again at equal sweep counts. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Alphabet
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

theorem cons (a : Mark) (u : Page) : enc (a::u)=atom a++enc u := rfl

theorem size (u : Page) : (enc u).length=5*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [cons,List.length_append,length,ih,List.length_cons];omega

theorem inject (u v : Page) (q : enc u=enc v) : u=v := by
  have f := congrArg List.length q
  rw [size,size] at f
  induction u generalizing v with
  | nil => cases v <;> simp_all <;> omega
  | cons a u ih =>
    cases v with
    | nil => simp at f;omega
    | cons b v =>
      rw [cons,cons] at q
      obtain ⟨g,h⟩ := List.append_inj q ((length _).trans (length _).symm)
      rw [List.length_cons,List.length_cons] at f
      rw [unique a b g,ih v h (by omega)]

theorem block (a b : Mark) (i : Fin 5)
    (g : (atom a)[i.val]?=some true) (q : (atom a).set i.val false=atom b) :
    a=2 ∧ b=3 ∧ i.val=3 := by decide +revert

theorem only (u v : Page) (i : Nat)
    (g : (enc u)[i]?=some true) (q : (enc u).set i false=enc v) :
    ∃l r,u=l++2::r ∧ v=l++3::r ∧ i=5*l.length+3 := by
  induction u generalizing v i with
  | nil => simp [enc] at g
  | cons a u ih =>
    cases v with
    | nil =>
      have h := congrArg List.length q
      rw [List.length_set,size,size,List.length_cons,List.length_nil] at h
      omega
    | cons b v =>
      rw [cons] at g
      rw [cons,cons] at q
      by_cases h : i<(atom a).length
      · rw [List.getElem?_append_left h] at g
        rw [List.set_append_left _ _ h] at q
        obtain ⟨r,e⟩ := List.append_inj q (by rw [List.length_set,length,length])
        obtain ⟨p,s,t⟩ := block a b ⟨i,by rwa [length] at h⟩ g r
        exact ⟨[],v,by rw [p,inject _ _ e];rfl,by rw [s];rfl,t⟩
      have k := Nat.le_of_not_lt h
      rw [List.getElem?_append_right k] at g
      rw [List.set_append_right _ _ k] at q
      obtain ⟨f,e⟩ := List.append_inj q ((length _).trans (length _).symm)
      obtain ⟨l,r,p,s,t⟩ := ih _ _ g e
      rw [length] at t k
      exact ⟨a::l,r,by rw [p];rfl,by rw [←unique a b f,s];rfl,by rw [List.length_cons];omega⟩

theorem extra (l r : Page) (n : Nat) :
    (image (l++2::r) n).length=(image (l++3::r) n).length+5*((n+2)/3) := by
  simp only [image,List.flatMap_append,List.flatMap_cons,List.length_append,pathLength,
    show (2 : Mark)≠3 by decide,if_false,if_true,show (2 : Mark).val=2 from rfl]
  omega

theorem permanent {x y : Word} {t s i : Nat} {u v : Page} (a : In x t u) (b : In y s v)
    (g : (line source x t)[i]?=some true) (h : (line source x t).set i false=line source y s)
    (n : Nat) :
    (line source x (start t u (n+1))).length=
      (line source y (start s v (n+1))).length+5*(n/3+1) := by
  rw [a.2] at g
  rw [a.2,b.2] at h
  obtain ⟨l,r,p,q,_⟩ := only u v i g h
  rw [(normal a (n+1)).2,(normal b (n+1)).2,p,q,extra]
  omega

end Rule30.ForwardLoom.Bobbin.Trit.Alphabet
