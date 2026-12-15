import Rule30.CompassBellApertureSevenPairRead

/-!
A uniform binary truth-table experiment after an arbitrarily long
delay. Ordinary inputs generate three of the four pairs. Single-site
and two-site edits cover all four pairs in every generated context.
-/
namespace Rule30.Watched.Control.Seven.Edge.PairGate

def initial (n : Nat) (g : Gate) (a b : Bool) :=
  paste (delayRail (reader g) 0 (readTime n)) (launched n a b)

theorem writes (n : Nat) (g : Gate) (a b : Bool) :
    let y := run (initial n g a b) (readTime n)
    y 2=first a b ∧ y 17=second a b ∧
    ∀ f e : Bool, Result (alter f e y) (value g a b f e) 55 := by
  have h := prelude (reader g) (d:=0) (standard n a b) (assembled n a b).1
  dsimp only [initial]
  rw [h.eq]
  obtain ⟨u,v⟩ := computed n a b
  refine ⟨u,v,?_⟩
  intro f e
  have r (s : Row) :
      alter f e (paste (reader g) s)=paste (reader g) (alter f e s) := by
    funext i
    by_cases l : i≤0
    · cases f <;> cases e <;> simp [alter,copy,paste,flip,l,
        show i≠17 by omega,show i≠2 by omega]
    cases f <;> cases e <;> simp [alter,copy,paste,flip,l]
  rw [r]
  exact choose (assembled n a b).2 g f e

theorem ordinary (n : Nat) (g : Gate) (a b : Bool) :
    Result (initial n g a b) (eval g (first a b) (second a b)) (readTime n+55) := by
  have h := prelude (reader g) (d:=0) (standard n a b) (assembled n a b).1
  have u := choose (assembled n a b).2 g false false
  simp only [alter,copy,if_false,Bool.false_eq_true,value,Bool.xor_false,Result] at u
  rw [Result]
  split
  · rename_i e
    rw [if_pos e] at u
    exact h.completes u
  rename_i e
  rw [if_neg e] at u
  exact fun a => u (h.eventual.mp a)

theorem arbitrary (n : Nat) (g : Gate) (a b x y : Bool) :
    let s := run (initial n g a b) (readTime n)
    let z := alter (s 2 ^^ x) (s 17 ^^ y) s
    z 2=x ∧ z 17=y ∧ (∀ i,i≠2 → i≠17 → z i=s i) ∧
      Result z (eval g x y) 55 := by
  let s := run (initial n g a b) (readTime n)
  have same (u v : Bool) : (u ^^ (u ^^ v))=v := by cases u <;> cases v <;> rfl
  have cells (p q : Bool) :
      alter p q s 2=(s 2 ^^ p) ∧ alter p q s 17=(s 17 ^^ q) ∧
      ∀ i : Int,i≠2 → i≠17 → alter p q s i=s i := by
    cases p <;> cases q <;> simp [alter,copy,flip]
    all_goals intros;try assumption
    all_goals split <;> first | assumption | rfl | contradiction | skip
    all_goals split <;> first | rfl | contradiction
  obtain ⟨u,v,z⟩ := cells (s 2 ^^ x) (s 17 ^^ y)
  obtain ⟨l,r,d⟩ := writes n g a b
  have e := d (s 2 ^^ x) (s 17 ^^ y)
  rw [value,←l,←r,same,same] at e
  exact ⟨u.trans (same _ _),v.trans (same _ _),z,e⟩

theorem tail (n d : Nat) (g : Gate) : Tail (delayRail (reader g) d n) (n+56) := by
  induction n generalizing d with
  | zero =>
    have a (cs : List Bool) : Tail (FeedRail.rewind cs terminal) (1+cs.length) := by
      induction cs with
      | nil => exact Tail.grow (r:=alternating) (n:=0) (fun _ => rfl) false
      | cons b cs ih => exact ih.grow b
    have u := a (pulses g)
    rw [show (pulses g).length=55 by simp [pulses]] at u
    exact u
  | succ n ih =>
    rw [delayRail,show n+1+56=n+56+1 by omega]
    exact (ih _).grow _

def size (n : Nat) := 6*(readTime n+56)
def install (n : Nat) (g : Gate) :=
  shell n (size n) (fun w => initial n g (inputs w).1 (inputs w).2)

theorem fixedElsewhere (n : Nat) (g : Gate) (a b : Bool) (i : Int)
    (p : i≠literalA n) (q : i≠literalB n) :
    initial n g a b i=initial n g false false i := by
  cases a <;> cases b <;> simp [initial,paste,panel,flip,p,q]

theorem wired (n : Nat) (g : Gate) (w : List Bool) :
    (install n g).row w=initial n g (inputs w).1 (inputs w).2 := by
  apply shell_eq
  · intro i
    rw [initial,paste,if_pos (by omega),show (- -↑(i+size n:Nat):Int).toNat=i+size n by omega]
    exact tail (readTime n) 0 g i
  intro i l
  have p : i≠literalA n := by unfold literalB at l;unfold literalA;omega
  rw [fixedElsewhere _ _ _ _ _ p (by omega),initial,paste,if_neg (by unfold literalB at l;omega)]
  rfl

theorem inputsAt (n : Nat) (g : Gate) (a b : Bool) :
    initial n g a b (literalA n)=(!a) ∧ initial n g a b (literalB n)=(!b) := by
  have h := literalPorts n false a b
  have p : ¬literalA n≤0 := by unfold literalA;omega
  have q : ¬literalB n≤0 := by unfold literalB;omega
  simpa only [initial,paste,circuit,p,q,if_false] using h

theorem final (n : Nat) (g : Gate) (a b : Bool) :
    Result ((install n g).row [a,b]) (eval g (first a b) (second a b)) (readTime n+55) := by
  rw [wired]
  exact ordinary n g a b

def encode (a b c d : Bool) : Gate :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat,
    by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

theorem allMaps (p : Bool → Bool → Bool) :
    ∃ g : Gate, ∀ u v : Bool, eval g u v=p u v := by
  have table : ∀ a b c d : Bool, let g:=encode a b c d; eval g false false=a ∧ eval g true false=b ∧
      eval g false true=c ∧ eval g true true=d := by decide +kernel
  obtain ⟨p0,p1,p2,p3⟩ := table (p false false) (p true false) (p false true) (p true true)
  refine ⟨encode (p false false) (p true false) (p false true) (p true true),?_⟩
  intro u v
  cases u <;> cases v
  · exact p0
  · exact p2
  · exact p1
  · exact p3

end Rule30.Watched.Control.Seven.Edge.PairGate
