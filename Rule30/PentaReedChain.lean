import Rule30.PentaReedStart

/-! A command consumes exactly one head event plus one event for
every appended symbol. The pulse count has no role in the reader. -/
namespace Rule30.Penta.Reed
open Rotor.Front.Pair.Compass.Queue (Panel)
open Veil
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def Grows (p : CTS.Program) (q : Panel) (x : Row) (n : Nat) :=
  ∀ i<n,walk p q x i<walk p q x (i+1)

theorem more {p : CTS.Program} {q : Panel} {x : Row} {n : Nat}
    (g : Grows p q x n) (l : walk p q x n<walk p q x (n+1)) :
    Grows p q x (n+1) := by
  intro i h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|a
  · exact l
  exact g _ a

variable (p : CTS.Program) (q : Panel) {m k s : Nat}
local notation "M" => Veil.mask q m s
local notation "X" => q.stream s

theorem chain (m0 : 0<m) (a : Bool) (w u v : Word) (n : Nat)
    (l : m≤k+1+w.length) (h : issue p k a=u++v)
    (e : walk p q X n=token p m (k+1) M (w++u) v.length) (g : Grows p q X n) :
    walk p q X (n+v.length)=token p m (k+1) M (w++issue p k a) 0 ∧
      Grows p q X (n+v.length) := by
  induction v generalizing u n with
  | nil => rw [h,List.append_nil];exact ⟨e,g⟩
  | cons d v ih =>
    have z := ample p k a
    rw [h,List.length_append,List.length_cons] at z
    have b : v.length+1<radix p := by omega
    have r : m≤k+1+(w++u).length := by rw [List.length_append];omega
    have f := push p q (s:=s) m0 r d b (target p k a _ _ _ h)
    rw [List.length_cons] at e
    have y : walk p q X (n+1)=token p m (k+1) M ((w++u)++[d]) v.length := by
      rw [walk,e]
      exact f.1
    have j := more g (by rw [e,y];exact f.2)
    rw [List.length_cons,show n+(v.length+1)=n+1+v.length by omega]
    apply ih (u++[d]) (n+1)
    · rw [List.append_assoc];exact h
    · rw [←List.append_assoc];exact y
    exact j

theorem command (m0 : 0<m) (a : Bool) (w : Word) (n : Nat)
    (l : m≤k+(a::w).length) (h : k<m → M k=a)
    (e : walk p q X n=token p m k M (a::w) 0) (g : Grows p q X n) :
    walk p q X (n+1+(issue p k a).length)=token p m (k+1) M (w++issue p k a) 0 ∧
      Grows p q X (n+1+(issue p k a).length) := by
  have r := pop p q m0 l h
  have f : walk p q X (n+1)=token p m (k+1) M w (issue p k a).length := by
    rw [walk,e]
    exact r.1
  have j := more g (by rw [e,f];exact r.2)
  rw [List.length_cons] at l
  exact chain p q m0 a w [] _ (n+1) (by omega) rfl (by rw [List.append_nil,f]) j

end Rule30.Penta.Reed
