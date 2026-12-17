import Rule30.GridDelayFiveTapeUse

/-!
An arbitrary finite input tape and a generated extension on one run.
Every input cell returns at a common period. At those same visits the
head executes the conditional writes while fresh, deeper cells display
all finite assignments and drive arbitrarily long local operations.
-/
namespace Rule30.Grid.DelayWord.Five.Tape
open Ruler (frame)
open Transit.Front (Rays)

def bound (n : Nat) : Int := -33-↑n
def span (n : Nat) := 32768*2^n
def literal (a : Bits) (n : Nat) (w : Nat → Bool) :=
  insert a (fun i => if bound n≤i then w (-34-i).toNat else false)

theorem layout (a : Bits) (n : Nat) (w : Nat → Bool) :
    let x := literal a n w
    footer x ∧ read x=a ∧
      (∀ i<n,x (-34-↑i)=w i) ∧ ∀ i<bound n,x i=false := by
  unfold literal
  dsimp only
  have f := inserted a (fun i => if bound n≤i then w (-34-i).toNat else false)
  refine ⟨f.1,f.2.1,?_,?_⟩
  · intro i l
    rw [f.2.2 _ (by omega),if_pos (by unfold bound;omega),
      show (-34-(-34-↑i:Int)).toNat=i by omega]
  intro i l
  rw [f.2.2 _ (by unfold bound at l;omega),if_neg (by omega)]

theorem edge_of {x : Row} (h : footer x) {n : Nat} (e : ∀ i<bound n,x i=false) :
    ∃ a,Center.Edge x a := by
  let y : Row := fun i => x (-i)
  have f : y≠fun _ => false := by
    intro g
    have d : x (-1)=false := congrFun g 1
    rw [h _ (by decide),edge.1] at d
    contradiction
  obtain ⟨a,p,u⟩ := exists_rightmost (r:=-bound n) f (fun i l => e _ (by omega))
  refine ⟨-a,(show ∀ c : Bool,c≠false → c=true by decide) _ p,?_⟩
  intro i l
  have g := u (-i) (by omega)
  unfold y at g
  rwa [Int.neg_neg] at g

theorem identical {x y : Row} (h : footer x) (g : footer y) (f : read y=read x) :
    ∀ i≥ -33,y i=x i := by
  intro i l
  by_cases s : -29≤i
  · exact (g _ s).trans (h _ s).symm
  rcases show i= -30 ∨ i= -31 ∨ i= -32 ∨ i= -33 by omega with rfl|rfl|rfl|rfl
  · exact congrArg Bits.p f
  · exact congrArg Bits.q f
  · exact congrArg Bits.z f
  exact congrArg Bits.w f

theorem header_return {x : Row} (h : footer x) :
    ∀ i≥ -33,frame x 32768 i=x i := by
  have u := identical h (returns h 4) ((at_round h 4).trans (four _))
  rwa [round,show 8192*4=32768 by decide] at u

/-- A four-round return suffices for the four head bits. Every
further cell costs at most one doubling, even on an infinite tape. -/
theorem tape_return {x : Row} (h : footer x) (n : Nat) :
    ∀ i≥bound n,frame x (span n) i=x i := by
  induction n with
  | zero =>
    rw [span,Nat.pow_zero,Nat.mul_one,bound,Int.natCast_zero,Int.sub_zero]
    exact header_return h
  | succ n ih =>
    intro i l
    have f := Ladder.toggle (z:=frame x (span n)) (u:=x) (j:=i)
      (fun j b => ih _ (by unfold bound at *;omega)) (span n)
    rw [Bool.xor_self,Bool.false_xor] at f
    rw [show span (n+1)=span n+span n by
      rw [span,span,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two],Ruler.add,f]

theorem deep {x : Row} (h : footer x) {n : Nat} (e : ∀ i<bound n,x i=false) :
    ∃ r,Rays x (span n) r ∧ ∀ i,r i<bound n-↑i := by
  obtain ⟨a,q⟩ := edge_of h e
  have p : Pulse.Blank x 3 := (installed h).2
  obtain ⟨r,g,_⟩ := Transit.Front.finite q p (span n)
    (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  have b : r 0<bound n := by
    by_cases l : bound n≤r 0
    · have z := (g 0).1
      rw [Nat.pow_zero,Nat.mul_one] at z
      exact False.elim (z (tape_return h _ _ l))
    omega
  exact ⟨r,g,fun i => by have := g.upper i;omega⟩

structure Run (y : Row) (a : Bits) : Prop where
  marker : armed y (-30)
  initial : read y=a
  firstUse : read (frame y 512)=first a
  secondUse : read (frame y 1024)=second (read (frame y 512))
  written : read (frame y 1024)=answer a
  output : frame y 1025 (-34)=(frame y 1024 (-34) ^^ ((answer a).w || a.z))
  next : read (frame y 8192)=cycle a

theorem repeat_at {x y : Row} (h : footer x) (g : ∀ i≥ -33,y i=x i) :
    Run y (read x) := by
  have f : footer y := fun i l => (g i (by omega)).trans (h _ l)
  have z : read y=read x := by
    rw [read,read,g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide)]
  have b := execute f
  rw [←z]
  have m := (detects f 0).mpr (by decide)
  rw [Ruler.origin] at m
  refine ⟨m,rfl,b.1,b.2.1,b.2.2,?_,full f⟩
  exact (write f).2.trans (by rw [(write f).1];rfl)

/-- Both operations below are autonomous. The western gate and the
head run simultaneously. No implication of a reverse signal between
them is assumed or needed. -/
theorem store (a : Bits) (n : Nat) (word : Nat → Bool) :
    let x := literal a n word
    ∃ r : Nat → Int,(∀ j,r j<bound n-↑j) ∧
    ∀ j len b,4*len≤j → ∀ (d : Bool) (w : Nat → Bool),
      ∃ q<2^(b+1),∀ m,
        let y := frame x (span n*2^j*(q+2^(b+1)*m))
        (∀ i≥bound n,y i=x i) ∧ Run y a ∧ y (r j)=d ∧ burst y (r j) len ∧
          ∀ k<b,y (r (j+(k+1)))=w k := by
  let x := literal a n word
  obtain ⟨h,u,_,e⟩ := layout a n word
  obtain ⟨r,g,f⟩ := deep h e
  refine ⟨r,f,?_⟩
  intro j len b l d w
  obtain ⟨q,p,v⟩ := Ladder.exhaustive g j 0 (b+1) (fun k => if k=0 then d else w (k-1))
  refine ⟨q,p,?_⟩
  intro m
  let k := q+2^(b+1)*m
  let y := frame x (span n*2^j*k)
  have up (i : Int) (a : r j<i) : y i=x i := by
    have z := g.right j 0 k a
    rw [Nat.zero_add,Ruler.origin] at z
    exact z
  have src (i : Nat) (b0 : i<b+1) : y (r (j+i))=if i=0 then d else w (i-1) := by
    simpa only [Ladder.phase,Ladder.delay,Nat.zero_add] using v m i b0
  have pos := f j
  refine ⟨fun i l => up _ (by omega),?_,src 0 (by omega),local_burst y _ _ ?_,?_⟩
  · have v0 : Run y (read x) :=
      repeat_at h (fun i z => up i (by unfold bound at pos;omega))
    have v1 : read x=a := u
    rw [v1] at v0
    exact v0
  · intro i l0 u0
    exact (up _ l0).trans (e _ (by omega))
  intro i z
  simpa using src (i+1) (by omega)

end Rule30.Grid.DelayWord.Five.Tape
