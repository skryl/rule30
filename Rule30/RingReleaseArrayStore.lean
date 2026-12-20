import Rule30.RingReleaseArrayGuard

/-! One initially writable raw bit at each address. It is the same
ray later used as the destination, and has no effect on the state of
any other register at any observation time. -/
namespace Rule30.RingRelease.Array
open RingScan
open RingChoice (fence stripe)
set_option Elab.async false
set_option maxHeartbeats 1000000

abbrev Contents := Nat → Bool
def mask (n m : Nat) (u : Contents) (i : Nat) :=
  (List.range m).any fun j => u j && decide (i=address n j)
def flip (n m : Nat) (u : Contents) (x : Tape) : Tape := fun i => x i ^^ mask n m u i
def initTape (n m : Nat) (f : Fields) (u : Contents) := flip n m u (seed n m f)
def loadRow (n m : Nat) (f : Fields) (u : Contents) := row (initTape n m f u)
def readCell (y : Row) (n m k j : Nat) :=
  run y (tick n m k) (↑(tick n m k)-↑(address n j))

variable {n m j i k : Nat}

theorem positions (p : 0<n) (a : i<j) : address n i<edge n j := by
  have d := (geometry p i).1
  have e : edge n (i+1)≤edge n j := Nat.mul_le_mul_left _ a
  omega

theorem member (u : Contents) :
    mask n m u i=true ↔ ∃j<m,u j=true ∧ i=address n j := by
  simp [mask,List.any_eq_true]

theorem off (n m : Nat) (u : Contents) (j : Nat)
    (l : edge n j≤i) (r : i<address n j) (p : 0<n) :
    mask n m u i=false := by
  apply Bool.eq_false_iff.mpr
  intro k
  obtain ⟨s,_,_,e⟩ := (member u).mp k
  rcases Nat.lt_trichotomy s j with a|a|a
  · have := positions p a;omega
  · subst s;omega
  have := positions p a
  have := (geometry p s).2;omega

theorem on (u : Contents) (p : 0<n) (a : j<m) : mask n m u (address n j)=u j := by
  apply Bool.eq_iff_iff.mpr
  rw [member]
  constructor
  · rintro ⟨s,l,e,d⟩
    rcases Nat.lt_trichotomy s j with r|r|r
    · have := positions p r;have := (geometry p j).2;omega
    · exact r ▸ e
    have := positions p r;have := (geometry p s).2;omega
  exact fun e => ⟨_,a,e,rfl⟩

theorem fixed (f : Fields) (u : Contents) (p : 0<n) (i : Int)
    (l : i>0 ∨ i≤-↑(edge n m)) : loadRow n m f u i=false := by
  rw [loadRow,row]
  split
  · rfl
  have e : mask n m u (-i).toNat=false := by
    apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨s,lt,_,h⟩ := (member _).mp g
    have := positions p lt;omega
  rw [initTape,flip,e,Bool.xor_false,seed,if_neg (by omega)]

theorem lastZero (f : Program) (p : 0<n) : board f n (target n 0)=false := by
  induction n with
  | zero => omega
  | succ n ih =>
    have b : size 0=0 := rfl
    cases n with
    | zero => rfl
    | succ n =>
      have u := earlier (show 0<n+1 by omega)
      rw [build,show target (n+1+1) 0=width (delay (n+1))+target (n+1) 0 by
         unfold target;rw [extent (n+1)];omega,right]
      exact ih (by omega)

theorem initial (f : Fields) (u : Contents) (p : 0<n) (a : j<m) :
    loadRow n m f u (-↑(address n j))=u j := by
  have b := values (n:=n) f a (target n 0) (target_lt p)
  rw [Nat.zero_add,lastZero _ p] at b
  rw [loadRow,row,if_neg (by omega),show (- -↑(address n j):Int).toNat=address n j by omega,
    initTape,flip,on u p a,show seed n m f (address n j)=false from b,Bool.false_xor]

theorem relates {x : Tape} (u : Contents) {r : Nat} (l : r≤size n)
    (p : 0<n) (a : j<m)
    (w : stripe x (beginAt n j r) (3*(size n-r))) :
    Rel x (flip n m u x) n j r (u j) := by
  refine ⟨w,fun i lo hi => ?_,?_⟩
  · rw [flip,off n m u j (by unfold beginAt at lo;omega) hi p,Bool.xor_false]
  rw [flip,on u p a]

theorem fromStart (f : Fields) (u : Contents) (p : 0<n) (a : j<m)
    (r : Nat) (l : r≤size n) :
    Rel (passes (seed n m f) r) (passes (initTape n m f u) r) n j r (u j) := by
  have b := (relates u (Nat.zero_le (size n)) p a (guarded f a)).advance r (by omega)
  rwa [Nat.zero_add] at b

theorem observed (f : Fields) (u : Contents) (a : j<m) (l : k<n) :
    readCell (loadRow n m f u) n m k j=(value (f j) 0 (k+1) ^^ u j) := by
  have p : 0<n := by omega
  have d := room l
  have b := positions p a
  have h := observe (initTape n m f u) (epoch n m k+1) (delay k+1) (address n j)
    (by unfold epoch length;omega) (by unfold epoch length;omega)
  simp only [atTime,Cascade.frame,Int.zero_add] at h
  refine h.trans ((fromStart f u p a _ d).data.trans ?_)
  rw [address,tap,portion f a _ d _ (target_lt p),read _ _ _ _ (by omega) l]

end Rule30.RingRelease.Array
