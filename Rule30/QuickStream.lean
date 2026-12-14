import Rule30.QuickArrayLive

/-!
The left clock at 42*k remains synchronized at every tick.
This permits exact prefix calculations for arbitrary later data.
A final known one protects the next step against the unknown suffix.
-/
namespace Rule30.Quick.Priority

variable {f : Nat → Bool} {k : Nat}

theorem First.center (h : First f k) (t : Nat) :
    run (wire f) t (base k)=Watched.clock t := by
  by_cases e : t≤21
  · rw [show (↑(base k):Int)=↑(base k)+(0:Int) by omega,h.start _ e _ (by decide),
      Watched.center]
  obtain ⟨d,rfl⟩ : ∃ d : Nat,t=21+d := ⟨t-21,by omega⟩
  have p : ∀ i : Fin 8, wall i.val 8=Watched.clock (21+i.val) := by decide
  rw [show (↑(base k):Int)=↑(site k)+(-8:Int) by unfold site;omega,
    h.left d _ (by decide),show (-(-8:Int)).toNat=8 by rfl,p ⟨d%8,by omega⟩,
    Watched.clock,Watched.clock,show (21+d%8)%4=(21+d)%4 by omega]

def Covers (x : Row) (k : Nat) (p : Nat × Nat) :=
  ∀ i<p.2, x (↑(base k)+(1+↑i))=p.1.testBit i

def advance (t : Nat) (p : Nat × Nat) : Nat × Nat :=
  (Watched.tick (Watched.clock t) p.1,trim p.1 p.2)

theorem Covers.step {p : Nat × Nat} {t : Nat} (a : Covers (run (wire f) t) k p)
    (h : First f k) : Covers (run (wire f) (t+1)) k (advance t p) := by
  let x := run (wire f) t
  let z := Watched.pack (List.ofFn (fun i : Fin (p.2+1) => x (↑(base k)+(1+↑i.val))))
  have eq (i : Nat) (hi : i≤p.2) : z.testBit i=x (↑(base k)+(1+↑i)) := by
    unfold z
    rw [Watched.pack_bit,List.getElem?_eq_getElem (by rw [List.length_ofFn];omega)]
    simp only [List.getElem_ofFn,Option.getD_some]
  have u : Agree z p.1 p.2 := fun i hi => (eq i (by omega)).trans (a i hi)
  intro i hi
  have lt : i<p.2 := by
    have b : trim p.1 p.2≤p.2 := by
      cases p with
      | mk y n =>
        cases n with
        | zero => exact Nat.le_refl _
        | succ n => simp only [trim];split <;> omega
    change i<trim p.1 p.2 at hi
    omega
  refine Eq.trans ?_ (u.forward (Watched.clock t) i hi)
  rw [run,Rule30.step,show (↑(base k):Int)+(1+↑i)+1=↑(base k)+(1+↑(i+1:Nat)) by omega]
  change localRule (x _) (x _) (x _) = _
  rw [←eq i (by omega),←eq (i+1) (by omega)]
  cases i with
  | zero =>
    rw [Watched.tick_zero,show (↑(base k):Int)+(1+↑(0:Nat))-1=↑(base k) by omega]
    exact congrArg (fun c => localRule c (z.testBit 0) (z.testBit 1)) (h.center t)
  | succ i =>
    rw [Watched.tick_next,show (↑(base k):Int)+(1+↑(i+1:Nat))-1=↑(base k)+(1+↑i) by omega,
      ←eq _ (by omega)]

def scan (p : Nat × Nat) : Nat → Nat × Nat
  | 0 => p
  | t+1 => advance t (scan p t)

theorem Covers.scan {p : Nat × Nat} (a : Covers (wire f) k p)
    (h : First f k) (t : Nat) : Covers (run (wire f) t) k (Priority.scan p t) := by
  induction t with
  | zero => exact a
  | succ t ih => exact ih.step h

def block (b : Bool) := if b then seed else 0x193264c9932

def stamp : List Bool → Nat
  | [] => 0x32
  | b::l => block b ||| (stamp l <<< 42)

def take (l : List Bool) : Nat × Nat := (stamp l,42*l.length+7)

private theorem stamp_bit (l : List Bool) (i : Nat) (hi : i<42*l.length+7) :
    (stamp l).testBit i =
      if i%42=7 then flags l (i/42) else Watched.wall 0 (1+↑i) := by
  induction l generalizing i with
  | nil =>
    simp only [List.length_nil] at hi
    rw [if_neg (by omega)]
    exact (show ∀ j : Fin 7, (0x32:Nat).testBit j.val=Watched.wall 0 (1+↑j.val) by decide)
      ⟨i,hi⟩
  | cons b l ih =>
    rw [stamp,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases small : i<42
    · rw [decide_eq_false (by omega : ¬42≤i),Bool.false_and,Bool.or_false,
        show i/42=0 by omega,show i%42=i by omega]
      exact (show ∀ c : Bool, ∀ j : Fin 42, (block c).testBit j.val=
          if j.val=7 then c else Watched.wall 0 (1+↑j.val) by decide +kernel) b ⟨i,small⟩
    have z : (block b).testBit i=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (show block b<2^42 by cases b <;> decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [z,Bool.false_or,decide_eq_true (by omega : 42≤i),Bool.true_and,
      ih _ (by rw [List.length_cons] at hi;omega),
      show (i-42)%42=i%42 by omega,show i/42=(i-42)/42+1 by omega]
    simp only [flags,List.getElem?_cons_succ,Watched.wall]
    rw [show ((1+↑(i-42:Nat):Int)%7)=((1+↑i:Int)%7) by omega]

def Follows (f : Nat → Bool) (k : Nat) (l : List Bool) :=
  ∀ i<l.length, f (k+1+i)=flags l i

theorem First.load (h : First f k) {l : List Bool} (a : Follows f k l) :
    Covers (wire f) k (take (true::l)) := by
  intro i hi
  change i<42*(true::l).length+7 at hi
  change _=(stamp (true::l)).testBit i
  rw [stamp_bit _ i hi]
  by_cases e : i%42=7
  · rw [if_pos e,show (↑(base k):Int)+(1+↑i)=↑(site (k+i/42)) by unfold site base;omega,input]
    cases u : i/42 with
    | zero => exact h.1
    | succ j =>
      rw [show k+(j+1)=k+1+j by omega]
      simpa only [flags,List.getElem?_cons_succ] using
        a j (by rw [List.length_cons] at hi;omega)
  rw [if_neg e,plain _ _ (by intro j;unfold site base;omega),Watched.wall,Watched.wall,
    show (↑(base k)+(1+↑i):Int)%7=(1+↑i:Int)%7 by unfold base;omega]

theorem First.sample (h : First f k) {l : List Bool} (a : Follows f k l)
    (t i : Nat) (hi : i+7<(scan (take (true::l)) t).2) :
    run (wire f) t (↑(site k)+↑i)=(scan (take (true::l)) t).1.testBit (i+7) := by
  rw [show (↑(site k):Int)+↑i=↑(base k)+(1+↑(i+7:Nat)) by unfold site;omega]
  exact (h.load a).scan h t _ hi

end Rule30.Quick.Priority
