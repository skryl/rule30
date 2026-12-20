import Rule30.BobbinLogicReturnWingsRackPiece

/-! No terminal made of a bounded number of bounded-period pieces
can serve arbitrarily wide Rack configurations. Every true branch
with a positive appendant spends an entire periodic piece except at
a bounded set of widths. The proof permits different periods and
different exponents at every width and on every branch. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift.Pieces
open Action (act below)
open HiddenTile.Ivy.Fifo (table)
set_option Elab.async false

variable {p : CTS.Program} {R : Nat → Nat → Code → Prop}
variable {n m t v k b : Nat} {g r : Code} {x y z : Tape}

def passes : Nat → Nat → Nat
  | 0,b => b
  | j+1,b => passes j (grow 32 b)

/-- A true append at a width with a shared initial string.
The successor terminal comes entirely from z. -/
theorem spend (h : Orbit p R) (e : R t (n+3) g) (a : add (table p t) true≠[])
    (eq : g (n+2)=x ++ z) (c : Pieces b k z)
    (ne : n≠m) (d : Emits R m y) (s : x <+: y) :
    ∃l f,R (t+1) (n+l+3) f ∧ Pieces (grow 32 b) k (f (n+l+2)) := by
  obtain ⟨l,f,w,j,u⟩ := emitsNext h e a
  rw [eq] at u
  have len := (room h ne j u d s).1
  have cover : f (n+2+l) <:+ below z (act x rear) := by
    rw [below.product] at u
    have q : f (n+2+l) <:+ below x rear ++ below z (act x rear) :=
      ⟨_,u.symm⟩
    exact List.suffix_of_suffix_length_le q (List.suffix_append _ _) (by omega)
  have q := (c.run (act x rear)).suffix cover
  rw [Action.length,show rear.length=32 from rfl] at q
  rw [show n+2+l=n+l+2 by omega] at j q
  exact ⟨l,f,j,q⟩

/-- False branches discard a symbol without adding another one. -/
theorem skip (h : Orbit p R) (j : Nat) (e : R t (n+j+3) g)
    (c : Pieces b k (g (n+j+2))) :
    ∃f,R (t+j) (n+3) f ∧ Pieces (passes j b) k (f (n+2)) := by
  induction j generalizing g t b with
  | zero => exact ⟨g,e,c⟩
  | succ j ih =>
    obtain ⟨f,d,s⟩ := fade h e
    have q := c.run dim
    rw [s,show dim.length=32 from rfl] at q
    rw [show t+j.succ=t+1+j by omega]
    exact ih d (q.suffix (List.suffix_append _ _))

def Cap (p : CTS.Program) (R : Nat → Nat → Code → Prop) (k b N : Nat) :=
  ∀t n g,R t (n+3) g → add (table p t) true≠[] → Pieces b k (g (n+2)) → n≤N

theorem limited (h : Orbit p R) {N : Nat}
    (bound : Cap p R k (passes (p.size-1) (grow 32 b)) N)
    (e : R t (n+3) g) (a : add (table p t) true≠[])
    (eq : g (n+2)=x ++ z) (c : Pieces b k z)
    (ne : n≠m) (d : Emits R m y) (s : x <+: y) : n≤N+p.size := by
  obtain ⟨l,f,q,r⟩ := spend h e a eq c ne d s
  by_cases u : p.size-1 ≤ n+l
  · obtain ⟨j,w⟩ := Nat.exists_eq_add_of_le u
    rw [Nat.add_comm _ j] at w
    rw [w] at q r
    obtain ⟨v,o,t'⟩ := skip h (p.size-1) q r
    have k := bound _ _ _ o (by rw [comesBack];exact a) t'
    omega
  omega

/-- At dates with a nonempty appendant, each fixed pair of piece
and period bounds covers only a bounded set of widths. -/
theorem activeCap (h : Orbit p R) (k b : Nat) : ∃N,Cap p R k b N := by
  induction k generalizing b with
  | zero =>
    obtain ⟨N,s⟩ := shortCap h 0 0
    refine ⟨N,?_⟩
    intro t n g e a q
    rw [Pieces] at q
    exact s _ _ _ e a (by simp [q])
  | succ k ih =>
    obtain ⟨N,s⟩ := ih (passes (p.size-1) (grow 32 b))
    let P := fun n u => N+p.size<n ∧ ∃t g x z,
      R t (n+3) g ∧ add (table p t) true≠[] ∧ g (n+2)=x ++ z ∧ Stream u x ∧ Pieces b k z
    have q : ∀u,u ∈ pool b → ∀n m,P n u → P m u → n=m := by
      rintro u _ n m ⟨l,t,g,x,z,e,a,v,i,o⟩ ⟨r,t',g',x',z',e',a',v',i',o'⟩
      apply Classical.byContradiction
      intro ne
      rcases comparable i i' with j|j
      · have d : x <+: g' (m+2) := by rw [v'];exact j.trans (List.prefix_append _ _)
        exact Nat.not_le_of_gt l (limited h s e a v o ne (emits h e' a') d)
      have d : x' <+: g (n+2) := by rw [v];exact j.trans (List.prefix_append _ _)
      exact Nat.not_le_of_gt r (limited h s e' a' v' o' (Ne.symm ne) (emits h e a) d)
    obtain ⟨M,f⟩ := finiteCap (B:=P) (pool b) q
    refine ⟨M+N+p.size,?_⟩
    intro t n g e a r
    obtain ⟨u,x,z,l,j,v,d⟩ := r
    by_cases c : N+p.size<n
    · have y := f _ (smallWord _ _ l) n ⟨c,t,g,x,z,e,a,d,j,v⟩
      omega
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift.Pieces
