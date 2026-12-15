import Rule30.DrainTable

/-! Every individual bit consumption before the final drain is
accounted for, including the zeros between data bits. -/
namespace Rule30.Drain.Machine
open CTS (Config next)
variable {S A : Type} {m : Machine S A}

def place (m : Machine S A) (i : Nat) (w : Word) : Config m.program :=
  ⟨⟨i%m.period,Nat.mod_lt _ m.period_pos⟩,w⟩

def quiet (c : Config m.program) :=
  c.tape≠[] ∧ c.tape≠[true] ∧ (c.tape.head?=some true → c.phase.val+1<m.period)

abbrev path (c : Config m.program) := iterateSource next c

structure Safe (c d : Config m.program) (n : Nat) : Prop where
  final : path c n=d
  earlier : ∀ i<n, quiet (path c i)

variable {c d e : Config m.program} {n k : Nat}

theorem split (c : Config m.program) (n k : Nat) :
    path c (n+k)=path (path c n) k := by
  induction n generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (next c)

theorem Safe.then (a : Safe c d n) (b : Safe d e k) : Safe c e (n+k) := by
  refine ⟨by rw [split,a.final,b.final],?_⟩
  intro j l
  by_cases g : j<n
  · exact a.earlier _ g
  rw [show j=n+(j-n) by omega,split,a.final]
  exact b.earlier _ (by omega)

def Sends (m : Machine S A) (i : Nat) (u : Word) (j : Nat) (v : Word) :=
  ∀ w, Safe (m.place i (u++w)) (m.place j (w++v)) u.length

variable {i j l : Nat} {u v w z : Word}

theorem Sends.all (a : m.Sends i u j v) :
    Safe (m.place i u) (m.place j v) u.length := by
  simpa using a []

theorem Sends.nil (m : Machine S A) (i : Nat) : m.Sends i [] i [] := by
  intro w
  simp only [List.append_nil,List.nil_append]
  exact ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Sends.seq (a : m.Sends i u j v) (b : m.Sends j w l z) :
    m.Sends i (u++w) l (v++z) := by
  intro tail
  have h := a (w++tail)
  rw [List.append_assoc w] at h
  rw [List.length_append,List.append_assoc u,←List.append_assoc tail]
  exact h.then (b (tail++v))

theorem Sends.land (a : m.Sends i u j v) (r : j%m.period=l%m.period) :
    m.Sends i u l v := by
  intro tail
  have e : m.place j (tail++v)=m.place l (tail++v) := by simp [place,r]
  rw [←e]
  exact a tail

theorem step (m : Machine S A) (i : Nat) (b : Bool) (w : Word) :
    next (m.place i (b::w))=
      m.place (i+1) (if b then w++m.table (i%m.period) else w) := by
  simp [place,next,program,Nat.mod_add_mod]

theorem padding (m : Machine S A) (i n : Nat) : m.Sends i (blank n) (i+n) [] := by
  induction n generalizing i with
  | zero => exact Sends.nil m i
  | succ n ih =>
    have a : m.Sends i [false] (i+1) [] := by
      intro w
      rw [List.append_nil]
      refine ⟨m.step i false w,?_⟩
      intro j h
      rw [show j=0 by simp at h;omega]
      simp [path,iterateSource,quiet,place]
    rw [show blank (n+1)=[false]++blank n by rw [blank,List.replicate_succ];rfl,
      show i+(n+1)=i+1+n by omega]
    exact a.seq (ih _)

theorem burst (m : Machine S A) (i n : Nat) (h : i+1<m.period) (a : 0<n) :
    m.Sends i (true::blank n) (i+1+n) (m.table i) := by
  intro tail
  have t : Safe (m.place i (true::(blank n++tail)))
      (m.place (i+1) (blank n++(tail++m.table i))) 1 := by
    constructor
    · have q := m.step i true (blank n++tail)
      rw [Nat.mod_eq_of_lt (by omega : i<m.period),List.append_assoc] at q
      exact q
    intro j e
    rw [show j=0 by omega]
    cases n with
    | zero => omega
    | succ n =>
      simp [quiet,path,iterateSource,place,blank,List.replicate_succ,
        Nat.mod_eq_of_lt (by omega : i<m.period),h]
  have f := m.padding (i+1) n (tail++m.table i)
  rw [List.append_nil,show (blank n).length=n from List.length_replicate] at f
  rw [List.cons_append,List.length_cons,blank,List.length_replicate,Nat.add_comm n 1]
  exact t.then f

theorem send (m : Machine S A) (i n j : Nat)
    (a : j+1<n) (b : i+j+1<m.period) :
    m.Sends i (hot n j) (i+n) (m.table (i+j)) := by
  have h := (m.padding i j).seq (m.burst (i+j) (n-(j+1)) b (by omega))
  rw [show i+j+1+(n-(j+1))=i+n by omega] at h
  exact h

end Rule30.Drain.Machine
