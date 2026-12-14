import Rule30.QuickLibraryPulseDeckRead

/-!
The two remembered results control a read at arbitrary depth.
The same hardware tests each intervening datum and selects one
member of the final pair. The entire left preparation is independent
of the initial register, and the tails do not depend on tape length.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Deck.Reach
open PairRead

def line (f : Nat → Bool) (n : Nat) (x y : Bool) : Script := fun i =>
  if i<n then .slot false (f i)
  else if i=n then .slot x y
  else .probe

def plan (l r : Bool) (f : Nat → Bool) (n : Nat) (x y : Bool) :=
  PairRead.program l r (line f n x y)

def start (a l r : Bool) (f : Nat → Bool) (n : Nat) (x y : Bool) :=
  Cap.start (plan l r f n x y) (n+6) (input a)

def carry (a l r : Bool) (f : Nat → Bool) : Nat → Bool
  | 0 => result a l r
  | i+1 => carry a l r f i && f i

variable {a l r x y : Bool} {f : Nat → Bool} {n k : Nat}

theorem enabled (a l r : Bool) (f : Nat → Bool) (k : Nat) :
    carry a l r f k=true ↔
      other a l r=false ∧ select a l r=true ∧ ∀ i<k, f i=true := by
  induction k with
  | zero => simp [carry,result]
  | succ k ih =>
    rw [carry,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨⟨u,v,h⟩,e⟩
      refine ⟨u,v,fun i hi => ?_⟩
      by_cases eq : i=k
      · exact eq.symm ▸ e
      exact h _ (by omega)
    rintro ⟨u,v,h⟩
    exact ⟨⟨u,v,fun i hi => h i (by omega)⟩,h k (by omega)⟩

theorem through (a l r : Bool) (f : Nat → Bool) (x y : Bool) (le : k≤n) :
    control (plan l r f n x y) (input a) (k+4)=carry a l r f k := by
  induction k with
  | zero => exact control_four _ _ _ _
  | succ k ih =>
    rw [show k+1+4=k+4+1 by omega,(valid a).update,ih (by omega),carry]
    rw [plan,PairRead.program,line,if_pos (by omega),Card.out,select]
    cases carry a l r f k <;> rfl

theorem test (a l r : Bool) (f : Nat → Bool) (x y : Bool) (lt : k<n) :
    let row := start a l r f n x y
    let t := 104*(k+4)
    run row t 2=carry a l r f k ∧ run row (t+26) 6=f k ∧
    run row (t+104) 2=(run row t 2 && f k) := by
  have ready := Cap.running (plan l r f n x y) (valid a) (by omega : k+4<n+6)
  rw [through a l r f x y (Nat.le_of_lt lt),
      show plan l r f n x y (k+4)=.slot false (f k) by
        rw [plan,PairRead.program,line,if_pos lt]] at ready
  dsimp only [start]
  rw [run_add,run_add,ready.control,ready.result]
  refine ⟨rfl,ready.addressed.2.2,?_⟩
  rw [Card.out,select]
  cases carry a l r f k <;> rfl

theorem addressed (a l r : Bool) (f : Nat → Bool) (n : Nat) (x y : Bool) :
    let row := start a l r f n x y
    let t := 104*(n+4)
    run row t 2=carry a l r f n ∧
    run row (t+8) 10=carry a l r f n ∧ run row (t+8) (-8)=x ∧
    run row (t+8) (-10)=y ∧ run row (t+26) 7=carry a l r f n ∧
    run row (t+26) 8=x ∧ run row (t+26) 6=y ∧
    run row (t+104) 2=select (carry a l r f n) x y := by
  have ready := Cap.running (plan l r f n x y) (valid a) (by omega : n+4<n+6)
  rw [through a l r f x y (Nat.le_refl n),
      show plan l r f n x y (n+4)=.slot x y by
        rw [plan,PairRead.program,line,if_neg (by omega),if_pos rfl]] at ready
  obtain ⟨d,h,j,_⟩ := ready.slot
  obtain ⟨b,u,v⟩ := ready.addressed
  simp only [start,run_add]
  exact ⟨ready.control,d,h,j,b,u,v,ready.result⟩

theorem last_control (a l r : Bool) (f : Nat → Bool) (n : Nat) (x y : Bool) :
    control (plan l r f n x y) (input a) (n+5)=select (carry a l r f n) x y := by
  rw [show n+5=n+4+1 by omega,(valid a).update,through a l r f x y (Nat.le_refl n),
    plan,PairRead.program,line,if_neg (by omega),if_pos rfl]
  rfl

private theorem probe_at (l r : Bool) (f : Nat → Bool) (x y : Bool) (lt : k<n+6) :
    plan l r f n x y k=.probe ↔ k=2 ∨ k=3 ∨ k=n+5 := by
  by_cases hi : 4≤k
  · obtain ⟨j,rfl⟩ : ∃ j, k=j+4 := ⟨k-4,by omega⟩
    rw [plan,PairRead.program,line]
    split
    · simp;omega
    split
    · simp;omega
    simp;omega
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> simp [plan,PairRead.program] <;> omega

theorem reports (a l r : Bool) (f : Nat → Bool) (n : Nat) (x y : Bool) (t : Nat) :
    alarm.fires (run (start a l r f n x y) t) ↔
      (t=312 ∧ other a l r=true) ∨
      (t=104*(n+5) ∧ select (carry a l r f n) x y=true) := by
  rw [start,Cap.exact_time _ (valid a)]
  have u : control (plan l r f n x y) (input a) 2=false := (reset a l r).bit
  have v : control (plan l r f n x y) (input a) 3=other a l r := (first a l r).bit
  constructor
  · rintro ⟨lt,m,c,b⟩
    rcases (probe_at l r f x y lt).mp c with e|e|e
    · rw [e,u] at b;contradiction
    · rw [e,v] at b;exact .inl ⟨by omega,b⟩
    rw [e,last_control] at b
    exact .inr ⟨by omega,b⟩
  rintro (⟨rfl,p⟩|⟨rfl,p⟩)
  · refine ⟨by omega,by decide,?_,?_⟩
    · exact (probe_at l r f x y (by omega : 312/104<n+6)).mpr (.inr (.inl rfl))
    exact v.trans p
  rw [show 104*(n+5)/104=n+5 by omega]
  exact ⟨by omega,by omega,(probe_at l r f x y (by omega : n+5<n+6)).mpr (.inr (.inr rfl)),
    (last_control _ _ _ _ _ _ _).trans p⟩

private theorem same_before {p q : Script} (j m : Nat) (le : k≤m)
    (h : ∀ i<k, p (j+i)=q (j+i)) :
    Same (Cap.rail p j m) (Cap.rail q j m) (104*k) := by
  induction k generalizing m j with
  | zero => intro i hi;omega
  | succ k ih =>
    obtain ⟨d,rfl⟩ : ∃ d, m=d+1 := ⟨m-1,by omega⟩
    rw [Cap.rail,Cap.rail,show 104*(k+1)=104+104*k by omega,show p j=q j from h 0 (by omega)]
    apply same_emit _ _
    apply ih (j+1) d (by omega)
    intro i hi
    rw [show j+1+i=j+(i+1) by omega]
    exact h _ (by omega)

/-- The last two data bits are encoded entirely at or beyond depth 104(n+4)+1. -/
theorem remote (a l r : Bool) (f : Nat → Bool) (n : Nat) (x y u v : Bool)
    (i : Int) (hi : -↑(104*(n+4):Nat)≤i) :
    start a l r f n x y i=start a l r f n u v i := by
  have same := same_before (p:=plan l r f n x y) (q:=plan l r f n u v)
    0 (n+6) (by omega : n+4≤n+6) (by
      intro z hz
      rw [Nat.zero_add]
      by_cases h : 4≤z
      · obtain ⟨j,rfl⟩ : ∃ j, z=j+4 := ⟨z-4,by omega⟩
        rw [plan,plan,PairRead.program,PairRead.program,line,line,if_pos (by omega),if_pos (by omega)]
      have e : z=0 ∨ z=1 ∨ z=2 ∨ z=3 := by omega
      rcases e with rfl|rfl|rfl|rfl <;> rfl)
  rw [start,start,Cap.start,Cap.start,seed,seed]
  split
  · exact same _ (by omega)
  rfl

/-- The initial control changes no prepared instruction or upper datum. -/
theorem address_local (a u l r : Bool) (f : Nat → Bool) (n : Nat) (x y : Bool)
    (i : Int) (hi : i<0 ∨ 13≤i) :
    start a l r f n x y i=start u l r f n x y i := by
  rw [start,start,Cap.start,Cap.start,seed,seed]
  split
  · rfl
  obtain ⟨j,e⟩ : ∃ j, i.toNat=13+j := ⟨i.toNat-13,by omega⟩
  rw [e,input,input,load_high,load_high]

theorem arbitrary_delay (n : Nat) (v : Bool) (t : Nat) :
    alarm.fires (run (start false true false (fun _ => true) n false v) t) ↔
      t=104*(n+5) ∧ v=true := by
  have c := (enabled false true false (fun _ => true) n).mpr ⟨rfl,rfl,fun _ _ => rfl⟩
  rw [reports,c]
  simp [other,select]

end Rule30.Quick.Seven.Library.Pulse.Deck.Reach
