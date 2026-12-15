import Rule30.CompassGrowthCounterRaceSumSim

/-!
A repeatable arithmetic return. The two next digits are 4
and 9. Starting at residue 2 they force two increments, then
seven decrements. Both return the corrected Y register to the
same drain and restore residue 2 on a smaller operand.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
open Stop (detector)

def pairs (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => 4+13*(9+13*pairs x k)

def family (x k : Nat) := 2+13*pairs x k
def high (v : Nat) := 2+13*(4+13*(9+13*v))
def middle (v : Nat) := 6+13*(9+13*v)

theorem rising (v : Nat) :
    0<high v/13 ∧ hit (phase (high v))=false ∧
    borrow (high v)=false ∧ width (high v)=2 ∧ rebuild (high v)=middle v := by
  have h : phase (high v)=phase 2 := by apply Fin.ext;dsimp [phase,high];omega
  have g : phase (high v/13)=phase 4 := by apply Fin.ext;dsimp [phase,high];omega
  rw [borrow,sign,width,count,rebuild,adjust,h,g,if_neg (by decide),if_neg (by decide)]
  exact ⟨by unfold high;omega,by decide +kernel,rfl,rfl,by change high v/13+2=middle v;unfold middle high;omega⟩

theorem falling (v : Nat) :
    0<middle v/13 ∧ hit (phase (middle v))=false ∧
    borrow (middle v)=true ∧ width (middle v)=7 ∧ rebuild (middle v)=2+13*v := by
  have h : phase (middle v)=phase 6 := by apply Fin.ext;dsimp [phase,middle];omega
  have g : phase (middle v/13)=phase 9 := by apply Fin.ext;dsimp [phase,middle];omega
  rw [borrow,sign,width,count,rebuild,adjust,h,g,if_pos (by decide),if_pos (by decide)]
  exact ⟨by unfold middle;omega,by decide +kernel,rfl,rfl,
    by change middle v/13-7=2+13*v;unfold middle;omega⟩

def Return (p : Nat) (z : Row) (m y : Nat) (b : Bool) (n : Nat) :=
  borrow y=b ∧ width y=n ∧
  Rel p (back p y (y/13)) (run z (date p m y (y/13))) ∧
  debit p (run z (date p m y (y/13))) (edge p+↑(date p m y (y/13)))=false ∧
  (∀ i<n,Rel p (tune p y i) (run z (correction p m y i)) ∧
    zero (run z (correction p m y i))=false) ∧
  Rel p (drain p (rebuild y) 0) (run z (visit p (origin m y)))

inductive Cycles (p : Nat) (z : Row) : Nat → Nat → Nat → Prop where
  | nil (m : Nat) : Cycles p z 0 m m
  | pair {m v k last : Nat}
      (up : Return p z m (high v) false 2)
      (down : Return p z (origin m (high v)) (middle v) true 7)
      (more : Cycles p z k (origin (origin m (high v)) (middle v)) last) :
      Cycles p z (k+1) m last

structure Live (p s m y : Nat) (r : Option (Fin 13)) (z : Row) : Prop
    extends Pass p s m y r z where
  dark : ∀ t<s,¬detector.fires (run z t)

variable {p s m y k x : Nat} {r : Option (Fin 13)} {z : Row}

theorem initial (p y : Nat) : Live p (meet p) 2 y none (board p p (plan y)) :=
  ⟨start p y,fun _ h => Cascade.safe _ (Nat.le_refl p) (Nat.le_refl p) (by omega)⟩

theorem Live.next (a : Live p s m y r z) (h : 0<y/13) (q : hit (phase y)=false) :
    Live p (finish p (m+y)) (origin m y) (rebuild y) (some (phase (y/13))) z := by
  refine ⟨a.toPass.next h q,?_⟩
  intro t l
  by_cases b : t<s
  · exact a.dark _ b
  exact a.toPass.safe (by omega) (by omega)

theorem returned (a : Live p s m y r z) (h : 0<y/13) (q : hit (phase y)=false) :
    Return p z m y (borrow y) (width y) := by
  refine ⟨rfl,rfl,.reload a.toPass (by omega) q _ (by omega),?_,?_,
    .down (a.next h q).toPass 0 (by omega)⟩
  · rw [readDebit a.toPass q (Nat.le_refl _) (Int.le_refl _),decide_eq_false (by omega)]
  exact fun i l => ⟨.tune a.toPass h q i l,correctRead a.toPass q l⟩

theorem progress (m y : Nat) : m+39≤origin m y := by
  unfold origin lastX refill delay;split <;> omega

theorem through (a : Live p s m (family x k) r z) :
    ∃ t n u,Cycles p z k m n ∧ m+78*k≤n ∧ Live p t n (family x 0) u z := by
  induction k generalizing s m r with
  | zero => exact ⟨s,m,r,.nil m,by omega,a⟩
  | succ k ih =>
    let v := pairs x k
    change Live p s m (high v) r z at a
    obtain ⟨h,f,b,w,g⟩ := rising v
    obtain ⟨l,e,c,o,j⟩ := falling v
    have up := returned a h f
    rw [b,w] at up
    have d := a.next h f
    rw [g] at d
    have down := returned d l e
    rw [c,o] at down
    have x' := d.next l e
    rw [j] at x'
    obtain ⟨t,n,u,more,bound,tail⟩ := ih x'
    have q := progress m (high v)
    have y := progress (origin m (high v)) (middle v)
    exact ⟨t,n,u,.pair up down more,by omega,tail⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
