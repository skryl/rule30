import Rule30.DoubleTapeCascade

/-! Prepare each later stage by a finite triangular inverse. Its
preparation is independent of the current borrow. The light cone
of the next program ends one cell before the incoming command. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler

def aim (base target : Row) (cut : Int) (t : Nat) : Nat → Row
  | 0 => base
  | n+1 =>
    let x := aim base target cut t n
    let k := cut-1-n
    attach x x k (target k ^^ (x k ^^ frame x t k))

variable {base target x y : Row} {j cut : Int} {n t : Nat} {ds : List Digit}

theorem aim.outside (base target : Row) (cut : Int) (t n : Nat) (j : Int)
    (away : j<cut-n ∨ cut≤j) : aim base target cut t n j=base j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [aim]
    dsimp only [attach]
    split
    · exact ih (by omega)
    rw [if_neg (by omega)]
    exact ih (by omega)

theorem aim.correct (base target : Row) (cut : Int) (t n : Nat) (j : Int)
    (lo : cut-n≤j) (hi : j<cut) : frame (aim base target cut t n) t j=target j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases first : j=cut-1-n
    · subst j
      rw [aim,attach.response]
      exact (show ∀ a b : Bool, (a ^^ b ^^ b)=a by decide) _ _
    have eq (i : Int) (l : j≤i) :
        aim base target cut t (n+1) i=aim base target cut t n i := by
      rw [aim]
      exact if_pos (by omega)
    exact (Ruler.same eq _ _ (Int.le_refl _)).trans (ih _ (by omega) hi)

def setDigit (base : Row) (j : Int) (d : Digit) : Row := fun k =>
  if j-16≤k ∧ k<j then (word d).testBit (k-(j-16)).toNat else base k

def compile (base : Row) (j : Int) : List Digit → Row
  | [] => base
  | d::ds =>
    aim (setDigit base j d) (compile base (j-16) ds) (j-16) 8 (16*ds.length)

def Match (x y : Row) (j : Int) (n : Nat) :=
  ∀ i, j-16*n≤i → i<j → x i=y i

theorem compile.outside (base : Row) (j : Int) (ds : List Digit) (i : Int)
    (away : i<j-16*ds.length ∨ j≤i) : compile base j ds i=base i := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    rw [List.length_cons] at away
    rw [compile,aim.outside _ _ _ _ _ _ (by omega),setDigit,if_neg (by omega)]

theorem compile.train (base : Row) (j : Int) (ds : List Digit)
    (eq : Match x (compile base j ds) j ds.length) (guard : x (j+1)=true) :
    Train x j ds := by
  induction ds generalizing x j with
  | nil => trivial
  | cons d ds ih =>
    rw [List.length_cons,compile] at eq
    have head : Stage x (j-16) d := by
      refine ⟨?_,by rwa [show j-16+17=j+1 by omega]⟩
      intro i hi
      rw [eq _ (by omega) (by omega),aim.outside _ _ _ _ _ _ (by omega),
        setDigit,if_pos (by omega),show (j-16+↑i-(j-16)).toNat=i by omega]
    refine ⟨head,ih (j:=j-16) ?_ head.run.2.2⟩
    intro i lo hi
    let u := aim (setDigit base j d) (compile base (j-16) ds) (j-16) 8 (16*ds.length)
    have bounded : frame x 8 i=frame u 8 i :=
      light_cone (fun k low high => eq _ (by omega) (by omega))
    exact bounded.trans (aim.correct _ _ _ _ _ _ (by omega) hi)

/-- A single finite program works with both possible values of the
external command. The two starting rows differ at most at that cell. -/
def start (base : Row) (j : Int) (ds : List Digit) (q : Bool) : Row := fun k =>
  if k=j then q else if k=j+1 then true else compile base j ds k

theorem start.ready (base : Row) (j : Int) (ds : List Digit) (q : Bool) :
    Train (start base j ds q) j ds := by
  refine compile.train base _ _ ?_ ?_
  · intro i lo hi
    rw [start,if_neg (by omega),if_neg (by omega)]
  rw [start,if_neg (by omega),if_pos rfl]

theorem start.compare (base : Row) (j : Int) (ds : List Digit) :
    let x := start base j ds false
    let y := start base j ds true
    (∀ k≠j, x k=y k) ∧
    opening x j ds.length=value ds ∧ opening y j ds.length=value ds ∧
    closing x j ds.length=value ds ∧
    last y j ds.length=decide (value ds=0) ∧
    closing y j ds.length+1=value ds+4^ds.length*(last y j ds.length).toNat := by
  have a := start.ready base j ds false
  have b := start.ready base j ds true
  have off : start base j ds false j=false := if_pos rfl
  have on : start base j ds true j=true := if_pos rfl
  refine ⟨?_,a.correct.1,b.correct.1,a.hold off,b.zero on,?_⟩
  · intro k ne
    rw [start,start,if_neg ne,if_neg ne]
  simpa only [on,Bool.toNat_true] using b.correct.2.2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
