import Rule30.WatchHeadEquitySeed

/-!
A finite spatial scan recovers two independent coordinates of a
configuration. The second mark gives the elapsed displacement and
the separation of the marks gives the initial station number.
-/
namespace Rule30.HeadEquity
open Quad.Hidden (bank code)
open HeadRates (shift)
open HeadBalances (seek)

def flag (x : Row) : Row := fun i => x i ^^ x (i+372)
def last (x : Row) (r : Nat) := seek (flag x) (-1) r r
def firstMark (x : Row) (r : Nat) := seek (flag x) (-1) (last x r-1116) r
def clock (x : Row) (r : Nat) := (firstMark x r-328).toNat
def origin (x : Row) (r : Nat) := (last x r-firstMark x r).toNat/372-3
def radius (u : Nat) (s : State) := s.time+372*(u+4)

variable {x : Row} {n : Nat} {s : State} {p : Tape} {j : Int}

theorem High.mark (h : High x n) (i : Int) (a : i=0 ∨ i=↑n+3) :
    flag x (372*i+328)=true := by
  rw [flag,h _ (by omega),h _ (by omega),show 372*i+328+372=372*(i+1)+328 by omega,
    Quad.Hidden.data,Quad.Hidden.data,marks,marks,decide_eq_true a,
    decide_eq_false (by omega)]
  rfl

private theorem sameEnd (a b : Bool) (i : Nat) (h : 328<i) (k : i<372) :
    (code a).testBit i=(code b).testBit i := by
  have z : ∀ a b : Bool, ∀ j : Fin 43,
      (code a).testBit (j.val+329)=(code b).testBit (j.val+329) := by decide +kernel
  have u := z a b ⟨i-329,by omega⟩
  simpa only [show i-329+329=i by omega] using u

theorem High.quiet (h : High x n) (i : Int) (lo : 328<i)
    (g : i<372*(↑n+2) ∨ 372*(↑n+3)+328<i) : flag x i=false := by
  rw [flag,h _ (by omega),h _ (by omega),bank,bank,
    show (i+372)%372=i%372 by omega,show (i+372)/372=i/372+1 by omega]
  by_cases e : 328<(i%372).toNat
  · rw [sameEnd (marks n (i/372)) (marks n (i/372+1)) _ e (by omega)]
    simp
  rw [marks,marks,decide_eq_false (by omega),decide_eq_false (by omega)]
  simp

private theorem find (h : x j=true) (k : Int) (r : Nat) (l : j≤k) (u : k≤j+r)
    (a : ∀ i,j<i → i≤k → x i=false) : seek x (-1) k r=j := by
  induction r generalizing k with
  | zero => rw [seek];omega
  | succ r ih =>
    rw [seek]
    by_cases e : k=j
    · rw [e,h,if_pos rfl]
    rw [a _ (by omega) (by omega),if_neg (by decide)]
    exact ih _ (by omega) (by omega) (fun i p q => a _ p (by omega))

theorem Engine.marks (h : Engine x n p s) (r : Nat) (g : radius n s≤r) :
    last x r=372*(↑n+3)+328+↑s.time ∧ firstMark x r=328+↑s.time := by
  unfold radius at g
  have eq (i : Int) : flag x (i+↑s.time)=flag (shift x s.time) i := by
    rw [flag,flag,shift,shift,show i+↑s.time+372=i+372+↑s.time by omega]
  have a : last x r=372*(↑n+3)+328+↑s.time := by
    refine find ?_ _ _ (by omega) (by omega) ?_
    · rw [eq]
      exact h.high.mark _ (Or.inr rfl)
    intro i hi _
    rw [←Int.sub_add_cancel i (s.time:Int),eq]
    exact h.high.quiet _ (by omega) (by omega)
  refine ⟨a,?_⟩
  rw [firstMark,a]
  refine find ?_ _ _ (by omega) (by omega) ?_
  · rw [eq,show (328:Int)=372*0+328 by decide]
    exact h.high.mark _ (Or.inl rfl)
  intro i hi hu
  rw [←Int.sub_add_cancel i (s.time:Int),eq]
  exact h.high.quiet _ (by omega) (by omega)

theorem Engine.coordinates (h : Engine x n p s) (r : Nat) (g : radius n s≤r) :
    clock x r=s.time ∧ origin x r=n := by
  obtain ⟨a,b⟩ := h.marks r g
  rw [clock,origin,b,a]
  omega

end Rule30.HeadEquity
