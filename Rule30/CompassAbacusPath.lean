import Rule30.CompassAbacusTable

/-!
Prefix actions on the ordinary cyclic tag transition. Quietness
is required at every pop, including the padding inside a token.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Abacus

abbrev Config (p : Program) := CTS.Config (compile p)

def here (p : Program) (i : Nat) (w : Word) : Config p :=
  ⟨⟨i%period p,Nat.mod_lt _ (period_pos p)⟩,w⟩

def signal {p : Program} (c : Config p) :=
  c.phase.val+1=period p ∧ c.tape.head?=some true

def quiet {p : Program} (c : Config p) : Prop :=
  c.tape≠[] ∧ c.tape≠[true] ∧ ¬signal c

abbrev walk {p : Program} := @iterateSource (Config p) (@CTS.next (compile p))

structure Segment {p : Program} (c : Config p) (d : Config p) (n : Nat) : Prop where
  reach : walk c n=d
  safe : ∀ j, j<n → quiet (walk c j)

def Acts (p : Program) (i : Nat) (u : Word) (j : Nat) (v : Word) :=
  ∀ tail, Segment (here p i (u++tail)) (here p j (tail++v)) u.length

variable {p : Program} {c d e : Config p} {n m : Nat}

theorem walkAdd (c : Config p) (n m : Nat) :
    walk c (n+m)=walk (walk c n) m := by
  induction n generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (CTS.next c)

theorem Segment.join (a : Segment c d n) (b : Segment d e m) : Segment c e (n+m) := by
  refine ⟨by rw [walkAdd,a.reach,b.reach],?_⟩
  intro j h
  by_cases l : j<n
  · exact a.safe _ l
  rw [show j=n+(j-n) by omega,walkAdd,a.reach]
  exact b.safe _ (by omega)

theorem Segment.tick (h : quiet c) (g : CTS.next c=d) : Segment c d 1 := by
  refine ⟨g,?_⟩
  intro j hj
  obtain rfl : j=0 := by omega
  exact h

variable {i j k : Nat} {u v w z : Word}

theorem Acts.nil (p : Program) (i : Nat) : Acts p i [] i [] := by
  intro tail
  rw [List.append_nil]
  exact ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Acts.join (a : Acts p i u j v) (b : Acts p j w k z) :
    Acts p i (u++w) k (v++z) := by
  intro tail
  have f := a (w++tail)
  rw [List.append_assoc w] at f
  rw [List.length_append,List.append_assoc u,←List.append_assoc tail]
  exact f.join (b (tail++v))

theorem hereAdd (p : Program) (i : Nat) (w : Word) :
    here p (i+period p) w=here p i w := by simp [here]

theorem stepBit (p : Program) (i : Nat) (b : Bool) (tail : Word) :
    CTS.next (here p i (b::tail))=
      here p (i+1) (if b then tail++table p (i%period p) else tail) := by
  simp [CTS.next,compile,here,Nat.mod_add_mod]

theorem skip (p : Program) (i n : Nat) : Acts p i (zeros n) (i+n) [] := by
  induction n generalizing i with
  | zero => exact .nil _ _
  | succ n ih =>
    have g : Acts p i [false] (i+1) [] := by
      intro tail
      rw [List.append_nil]
      exact .tick (by simp [quiet,signal,here]) (stepBit _ _ false _)
    rw [show zeros (n+1)=[false]++zeros n by rw [zeros,List.replicate_succ];rfl,
      show i+(n+1)=i+1+n by omega]
    exact g.join (ih _)

theorem fire (p : Program) (i : Nat) (h : i+1<period p) :
    Acts p i [true,false] (i+2) (table p i) := by
  intro tail
  have a : Segment (here p i (true::false::tail))
      (here p (i+1) (false::(tail++table p i))) 1 := by
    apply Segment.tick
    · simp [quiet,signal,here,Nat.mod_eq_of_lt (by omega : i<period p)]
      omega
    rw [stepBit,Nat.mod_eq_of_lt (by omega : i<period p)]
    rfl
  have b := skip p (i+1) 1 (tail++table p i)
  rw [List.append_nil] at b
  exact a.join b

theorem pulse (p : Program) (i n : Nat) (h : i+1<period p) (g : 0<n) :
    Acts p i (true::zeros n) (i+1+n) (table p i) := by
  obtain _|n := n
  · contradiction
  have a := (fire p i h).join (skip p (i+2) n)
  rw [List.append_nil,show i+2+n=i+1+(n+1) by omega] at a
  rw [zeros,List.replicate_succ]
  exact a

theorem delayed (p : Program) (i n : Nat) (h : i+2<period p) (g : 0<n) :
    Acts p i (false::true::zeros n) (i+2+n) (table p (i+1)) := by
  exact (skip p i 1).join (pulse p (i+1) n h g)


theorem Acts.wrap (a : Acts p i u (j+period p) v) : Acts p i u j v := by
  intro tail
  have g := a tail
  rw [hereAdd] at g
  exact g

theorem Acts.many (a : Acts p i u i v) (n : Nat) :
    Acts p i (copies u n) i (copies v n) := by
  induction n with
  | zero => exact .nil _ _
  | succ n ih => exact ih.join a

end Rule30.Rotor.Front.Pair.Compass.Abacus
