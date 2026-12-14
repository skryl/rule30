import Rule30.TideUndo

/-!
A compiler for a single prescribed visit, however late. All reverse
steps are part of initial preparation. The executing row uses only
forward Rule 30 ticks. The same procedure reads back an earlier row
after arbitrarily many changes to the length of the field.
-/
namespace Rule30.Tide

def rewind (y : Row) (r : Int) : Nat → Row
  | 0 => y
  | n+1 => rewind (undo y r) (r-1) n

theorem rewind_run {x : Row} {r : Int} (h : ∀ k, r<k → x k=false) (t : Nat) :
    rewind (run x t) (r+↑t) t=x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have z (n : Nat) (i : Int) (a : r+↑n<i) : run x n i=false := by
      induction n generalizing i with
      | zero => exact h i (by omega)
      | succ n g =>
        rw [run,step,g _ (by omega),g _ (by omega),g _ (by omega)]
        rfl
    have u (k : Int) (b : r+↑(t+1:Nat)≤k) : run x t k=false := z t k (by omega)
    rw [rewind,run,recover u,show r+↑(t+1:Nat)-1=r+↑t by omega,ih]

theorem compile {y : Row} {r l : Int} {t : Nat}
    (a : ∀ k, k<l → y k=substrate t k) (p : y r=true) (b : ∀ k, r<k → y k=false) :
    let x := rewind y r t
    run x t=y ∧ (∀ i, i<l-24*↑t → x i=substrate 0 i) ∧
      x (r-↑t)=true ∧ (∀ i, r-↑t<i → x i=false) := by
  induction t generalizing l r y with
  | zero => simpa [run,rewind] using And.intro (Eq.refl y) (And.intro a (And.intro p b))
  | succ t ih =>
    have h := forward b
    have w (i : Int) (m : i<l-24) : undo y r i=substrate t i :=
      wall h (fun k _ d => a _ (by omega))
    have g := ih w (previous p) (fun i u => empty y (by omega))
    dsimp only [rewind] at g ⊢
    rw [run,g.1,h,show r-↑(t+1:Nat)=r-1-↑t by omega,
      show l-24*↑(t+1:Nat)=l-24-24*↑t by omega]
    exact ⟨rfl,g.2⟩

namespace Board

def prepare (t : Nat) (r l : Int) (y : Row) (m : l≤r)
    (a : ∀ k, k<l → y k=substrate t k) (p : y r=true) (b : ∀ k, r<k → y k=false) :
    Board where
  x := rewind y r t
  left := l-24*↑t
  right := r-↑t
  bound := by omega
  west := (compile a p b).2.1
  top := (compile a p b).2.2.1
  blank := (compile a p b).2.2.2

theorem retrieve (s : Board) (t n : Nat) :
    rewind (run s.x (t+n)) (s.right+↑(t+n:Nat)) n=run s.x t := by
  rw [run_add,show s.right+↑(t+n:Nat)=s.right+↑t+↑n by omega]
  exact rewind_run (s.zeroes t) n

theorem uniqueSeed (s : Board) (t : Nat) :
    rewind (run s.x t) (s.right+↑t) t=s.x := rewind_run s.blank t

def target (t : Nat) (k : Int) (w : List Bool) : Row := fun i =>
  if i<k then substrate t i else if i=k then !substrate t k else (install k w).x i

theorem targetCut (t : Nat) (k : Int) (w : List Bool) :
    Cut (target t k w) t k := by
  constructor
  · intro i l
    simp [target,l]
  simp [target]

theorem targetTop (t : Nat) (k : Int) (w : List Bool) :
    target t k w (k+↑w.length+1)=true := by
  rw [target,if_neg (by omega),if_neg (by omega)]
  exact (install k w).top

theorem targetEnd (t : Nat) (k : Int) (w : List Bool) (i : Int) (a : k+↑w.length+1<i) :
    target t k w i=false := by
  rw [target,if_neg (by omega),if_neg (by omega)]
  exact (install k w).blank i a

def load (t : Nat) (k : Int) (w : List Bool) :=
  prepare t (k+↑w.length+1) k (target t k w) (by omega)
    (targetCut t k w).before (targetTop t k w) (targetEnd t k w)

theorem loaded (t : Nat) (k : Int) (w : List Bool) :
    run (load t k w).x t=target t k w :=
  (compile (targetCut t k w).before (targetTop t k w) (targetEnd t k w)).1

theorem ready (t : Nat) (k : Int) (w : List Bool) : (load t k w).pos t=k := by
  apply ((load t k w).cut t).unique
  rw [loaded]
  exact targetCut _ _ _

theorem content (t : Nat) (k : Int) (w : List Bool) (u : Fin w.length) :
    run (load t k w).x t (k+1+↑u.val)=w[u.val] := by
  rw [loaded,target,if_neg (by omega),if_neg (by omega),data]

def swap (x : Row) (i : Int) : Row := fun j => if j=i then !x j else x j

variable (s : Board) (t : Nat)

def alternateRow : Row := swap (run s.x t) (s.pos t+1)

theorem otherCut : Cut (s.alternateRow t) t (s.pos t) := by
  constructor
  · intro k h
    rw [alternateRow,swap,if_neg (by omega)]
    exact (s.cut t).before _ h
  rw [alternateRow,swap,if_neg (by omega)]
  exact (s.cut t).different

theorem otherTop (u : 8<s.width t) : s.alternateRow t (s.right+↑t)=true := by
  unfold width at u
  rw [alternateRow,swap,if_neg (by omega),s.endBit]

theorem otherEnd (u : 8<s.width t) (i : Int) (b : s.right+↑t<i) :
    s.alternateRow t i=false := by
  unfold width at u
  rw [alternateRow,swap,if_neg (by omega),s.zeroes t i b]

def alternative (u : 8<s.width t) : Board :=
  prepare t (s.right+↑t) (s.pos t) (s.alternateRow t) (by unfold width at u; omega)
    (s.otherCut t).before (s.otherTop t u) (s.otherEnd t u)

theorem otherVisit (u : 8<s.width t) :
    run (s.alternative t u).x t=s.alternateRow t :=
  (compile (s.otherCut t).before (s.otherTop t u) (s.otherEnd t u)).1

theorem comparison (u : 8<s.width t) (h : s.width (t+1)<s.width t) :
    let r := s.alternative t u
    run r.x t=swap (run s.x t) (s.pos t+1) ∧ r.pos t=s.pos t ∧
    r.width t=s.width t ∧ r.width t≤r.width (t+1) := by
  let r := s.alternative t u
  have g : run r.x t=s.alternateRow t := s.otherVisit t u
  have c : r.pos t=s.pos t := by
    apply (r.cut t).unique
    rw [g]
    exact s.otherCut t
  have e : r.right=s.right := by
    change s.right+↑t-↑t=s.right
    omega
  have d := (s.cut t).sensitive ((s.shorter t).mpr h) (s.otherCut t) (by
    simp [alternateRow,swap])
  refine ⟨g,c,?_,?_⟩
  · change r.width t=s.width t
    rw [width,width,c,e]
  apply Int.le_of_not_gt
  intro a
  have q := (r.shorter t).mpr a
  rw [c,g,d] at q
  contradiction

end Board
end Rule30.Tide
