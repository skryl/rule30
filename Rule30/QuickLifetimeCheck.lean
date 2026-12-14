import Rule30.QuickLifetime

/-!
Each box lists allowed words at sites 1 through 16. A routing
certificate sends every word and either bit at site 17 to a
listed word in the next box. Site 17 may change at every step.
-/
namespace Rule30.Quick.Lifetime

structure Box where
  size : Nat
  bits : Nat

def Box.get (s : Box) (i : Nat) := (s.bits >>> (16*i)) % 65536
def InBox (x : Nat) (s : Box) := ∃ i : Fin s.size, x%65536=s.get i.val

def index (r i : Nat) := (r >>> (7*i)) % 128
abbrev Witness (s : Box) (x r i : Nat) :=
  index r i<s.size ∧ x%65536=s.get (index r i)
def append (x : Nat) (fresh : Bool) := if fresh then x+65536 else x
abbrev Pass (q : Decade.Pair) (s d : Box) (r : Nat) :=
  ∀ i : Fin s.size, Decade.Matches q (s.get i.val) ∧ ∀ b : Bool,
    Witness d (Watched.tick q.1 (append (s.get i.val) b)) r (2*i.val+b.toNat)

instance (q : Decade.Pair) (x : Nat) : Decidable (Decade.Matches q x) := by
  unfold Decade.Matches
  infer_instance

theorem wide (x : Nat) : ∃ b : Bool, x%131072=append (x%65536) b := by
  by_cases h : x%131072<65536
  · exact ⟨false,by change x%131072=x%65536;omega⟩
  exact ⟨true,by change x%131072=x%65536+65536;omega⟩

variable {x r : Nat} {q : Decade.Pair} {s d : Box}

theorem advance (h : InBox x s) (p : Pass q s d r) :
    Decade.Matches q x ∧ InBox (Watched.tick q.1 x) d := by
  obtain ⟨i,e⟩ := h
  constructor
  · have v : x.testBit 0=(s.get i.val).testBit 0 :=
      (Agree.truncate x 16 0 (by decide)).trans (congrArg (fun y : Nat => y.testBit 0) e)
    rw [Decade.Matches,v]
    exact (p i).1
  obtain ⟨b,f⟩ := wide x
  have y := (p i).2 b
  refine ⟨⟨_,y.1⟩,?_⟩
  have g := Twenty.equal_mod ((Agree.truncate x (16+1)).tick q.1)
  change Watched.tick q.1 x%65536=Watched.tick q.1 (x%131072)%65536 at g
  rw [g,f,e]
  exact y.2

def storeBit (x : Nat) (v : Bool) := if x.testBit 6=v then x else x ^^^ 64

theorem stored_bit (x : Nat) (v : Bool) (i : Nat) :
    (storeBit x v).testBit i = if i=6 then v else x.testBit i := by
  by_cases e : i=6
  · subst i
    cases h : x.testBit 6 <;> cases v <;> simp [storeBit,h,Nat.testBit_xor] <;> decide
  have f : (64:Nat).testBit i=false :=
    Nat.testBit_two_pow_of_ne (n:=6) (by omega)
  simp [storeBit,e]
  split <;> simp [f]

abbrev Write (v : Bool) (s d : Box) (r : Nat) :=
  ∀ i : Fin s.size, Witness d (storeBit (s.get i.val) v) r i.val

theorem replace (h : InBox x s) {v : Bool} (p : Write v s d r) :
    InBox (storeBit x v) d := by
  obtain ⟨i,e⟩ := h
  have a : Agree (storeBit x v) (storeBit (x%65536) v) 16 := by
    intro j l
    rw [stored_bit,stored_bit,Agree.truncate x 16 j l]
  refine ⟨⟨_,(p i).1⟩,(Twenty.equal_mod a).trans ?_⟩
  rw [e]
  exact (p i).2

end Rule30.Quick.Lifetime
