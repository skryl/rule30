import Rule30.ForwardLoomBobbinNilpotent

/-! One word, two independent actions. The starting phase chooses
which action operates on the remaining coordinates. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action

abbrev a : Tape := [0]
abbrev b : Tape := [1]
abbrev c : Tape := [2]
abbrev d : Tape := [3]
abbrev e : Tape := [4]
abbrev h : Tape := [3,3,3,0,3,3]

structure Pair (k n : Nat) (x y : Tape) where
  word : Tape
  left : (send 0 word).write=0
  right : (send 1 word).write=1
  falseCase : Near k n (send 0 word).ones x
  trueCase : Near k n (send 1 word).ones y

variable {k n : Nat} {x y u v r s : Tape}

def Pair.ab (k n : Nat) : Pair k n a b :=
  ⟨a,rfl,rfl,Near.refl _ _ _,Near.refl _ _ _⟩

def Pair.cd (k n : Nat) : Pair k n c d :=
  ⟨b,rfl,rfl,Near.refl _ _ _,Near.refl _ _ _⟩

def Pair.de (k n : Nat) : Pair k n d e :=
  ⟨h,rfl,rfl,Near.refl _ _ _,Near.refl _ _ _⟩

def Pair.ea (k n : Nat) : Pair k n e a :=
  ⟨[3,3,3,3,0,3],rfl,rfl,Near.refl _ _ _,Near.refl _ _ _⟩

def Pair.unit (k n : Nat) : Pair k n [] [] :=
  ⟨[],rfl,rfl,Near.refl _ _ _,Near.refl _ _ _⟩

def Pair.replace (p : Pair k n x y) (f : Near k n x u) (g : Near k n y v) :
    Pair k n u v := by
  obtain ⟨w,t,l,q,j⟩ := p
  exact ⟨w,t,l,q.trans f,j.trans g⟩

def Pair.product (p : Pair k n x y) (q : Pair k n u v) :
    Pair k n (x++u) (y++v) := by
  obtain ⟨w,t,l,f,g⟩ := p
  obtain ⟨z,i,j,f',g'⟩ := q
  refine ⟨w++z,?_,?_,?_,?_⟩
  · rw [send.append,t];exact i
  · rw [send.append,l];exact j
  · rw [send.append,t];exact f.prod f'
  rw [send.append,l];exact g.prod g'

def Pair.power (p : Pair k n x y) : (i : Nat) → Pair k n (rep x i) (rep y i)
  | 0 => Pair.unit _ _
  | i+1 => p.product (p.power i)

def Pair.reverse (p : Pair k n x y) : Pair k n (inv k x) (inv k y) :=
  p.power _

def Pair.rotate (p : Pair k (n+1) x y) (q : Pair k n u v)
    (f : Near k n (conj k x u) r) (g : Near k n (conj k y v) s) :
    Pair k n r s := by
  obtain ⟨w,t,l,b0,b1⟩ := p
  have a : Pair k n (send 0 w).ones (send 1 w).ones :=
    ⟨w,t,l,Near.refl _ _ _,Near.refl _ _ _⟩
  apply ((a.product q).product a.reverse).replace
  · exact (b0.conjugate (Near.refl _ _ _)).trans f
  exact (b1.conjugate (Near.refl _ _ _)).trans g

theorem same (f : ∀p,send p x=send p y) : Near k n x y := by
  apply Near.promote
  intro z _
  cases z with
  | nil => rfl
  | cons p z => rw [act,act,f]

theorem inverseAs (f : ∀p,send p (x++y)=send p []) : Near k n (inv k x) y := by
  have p := (same (k:=k) (n:=n) f).symm.left (inv k x)
  have q := (cancelRL x k n).right y
  simp only [List.append_nil,List.nil_append,List.append_assoc] at p q
  exact p.trans q

theorem orbit (u : Tape) (f : ∀p,send p (x++u)=send p [])
    (g : ∀p,send p (x++y++u)=send p v) : Near k n (conj k x y) v :=
  ((inverseAs f).left (x++y)).trans (same g)

theorem stay (x : Tape) : Near k n (conj k [] x) x := by
  apply orbit []
  · intro p;rfl
  intro p;simp

theorem dEmpty (u : Tape) : Near k n (conj k u []) [] := by
  rw [conj,List.append_nil]
  exact cancelLR _ _ _

theorem d1a : Near k n (conj k d a) c := by
  apply orbit [3,3,3,3] <;> decide +revert

theorem d2a : Near k n (conj k (rep d 2) a) b := by
  apply orbit [3,3,3] <;> decide +revert

theorem d3b : Near k n (conj k (rep d 3) b) a := by
  apply orbit [3,3] <;> decide +revert

theorem d2h : Near k n (conj k (rep d 2) h) a := by
  apply orbit [3,3,3] <;> decide +revert

theorem d3a : Near k n (conj k (rep d 3) a) h := by
  apply orbit [3,3] <;> decide +revert

theorem eh : Near k n e (b++h) := by apply same;decide +revert

end Rule30.ForwardLoom.Bobbin.Fifo.Action
