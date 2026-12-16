import Rule30.PentaSailFind

/-! An equality advances one ray west. A mismatch ends the search.
The odd delay stores the first sample in the date itself. -/
namespace Rule30.Penta.Sail
set_option Elab.async false

def alarm (u : Nat) := Reed.empty (date u)

def step (p : CTS.Program) (u : Nat) (b : Bool) :=
  if alarm u then u
  else
    let t := date u
    let a := part p u
    if a=0 then u+H p t*delay b
    else
      let old := decide (a=3)
      if old=b then u+H p t*(4-a)
      else stamp (Reed.step p t old)

def walk (p : CTS.Program) (x : Row) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let u := walk p x i
    step p u (cell p x u)

def detects (p : CTS.Program) (x : Row) := ∃i,alarm (walk p x i)=true

variable (p : CTS.Program) {s t j : Nat}
local notation "X" => panel.stream s

theorem bound (b : Bool) : 0<delay b ∧ delay b≤3 ∧ decide (delay b=3)=b := by
  cases b <;> decide

theorem start (h : Reed.empty t=false) (l : j≤depth p t) (b : Bool) :
    step p (window p t j 0) b=window p t j (delay b) ∧
      window p t j 0<window p t j (delay b) := by
  have f := fields p (Nat.le_trans l (range p t)) (show 0≤3 by decide)
  have a : window p t j (delay b)=window p t j 0+H p t*delay b := by
    rw [window,window,elapsed,elapsed,Nat.add_zero,Nat.mul_add]
    omega
  refine ⟨?_,by rw [a];exact Nat.lt_add_of_pos_right (Nat.mul_pos (positive p t) (bound b).1)⟩
  simp only [step,alarm,f.1,f.2.2,h,if_true,Bool.false_eq_true,if_false,a]

theorem miss (h : Reed.empty t=false) (l : j<depth p t) (b : Bool) :
    step p (window p t j (delay b)) b=window p t (j+1) 0 ∧
      window p t j (delay b)<window p t (j+1) 0 := by
  have f := fields p (Nat.le_trans (Nat.le_of_lt l) (range p t)) (bound b).2.1
  have v := bound b
  have a : window p t (j+1) 0=window p t j (delay b)+H p t*(4-delay b) := by
    rw [window,window,elapsed,elapsed,Nat.add_zero,
      show 4*(j+1)=4*j+delay b+(4-delay b) by omega,Nat.mul_add]
    omega
  refine ⟨?_,by rw [a];exact Nat.lt_add_of_pos_right (Nat.mul_pos (positive p t) (by omega))⟩
  simp only [step,alarm,f.1,f.2.2,h,if_true,Bool.false_eq_true,if_false,a,
    Nat.ne_of_gt v.1,v.2.2]

theorem hit (h : Reed.empty t=false) (b : Bool) :
    step p (window p t (depth p t) (delay b)) (!b)=stamp (Reed.step p t b) := by
  have f := fields p (range p t) (bound b).2.1
  have v := bound b
  simp only [step,alarm,f.1,f.2.2,h,if_true,Bool.false_eq_true,if_false,
    Nat.ne_of_gt v.1,v.2.2,show b≠(!b) by cases b <;> decide]

def Grows (p : CTS.Program) (x : Row) (n : Nat) :=
  ∀ i<n,walk p x i<walk p x (i+1)

theorem more {n : Nat} {x : Row} (e : Grows p x n) (h : walk p x n<walk p x (n+1)) :
    Grows p x (n+1) := by
  intro i u
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|g
  · exact h
  exact e i g

theorem read {n : Nat} (h : Reed.empty t=false) (l : j≤depth p t)
    (a : walk p X n=window p t j 0) (g : Grows p X n) :
    let b := cell p X (window p t j 0)
    walk p X (n+1)=window p t j (delay b) ∧ Grows p X (n+1) := by
  have v := start p h l (cell p X (window p t j 0))
  have c : walk p X (n+1)=window p t j (delay (cell p X (window p t j 0))) := by
    rw [walk,a];exact v.1
  exact ⟨c,more p g (by rw [a,c];exact v.2)⟩

theorem across {n : Nat} (h : Reed.empty t=false)
    (a : walk p X n=stamp t) (g : Grows p X n) (l : j≤depth p t) :
    walk p X (n+2*j)=window p t j 0 ∧ Grows p X (n+2*j) := by
  induction j with
  | zero => rw [Nat.mul_zero,Nat.add_zero,entry];exact ⟨a,g⟩
  | succ j ih =>
    obtain ⟨e,f⟩ := ih (by omega)
    obtain ⟨v,m⟩ := read p h (by omega : j≤depth p t) e f
    let b := cell p X (window p t j 0)
    have r := miss p h (show j<depth p t from l) b
    have u : cell p X (window p t j (delay b))=b := by
      rw [pair p s t j (by omega) b,if_neg (by omega)]
    rw [show n+2*(j+1)=n+2*j+1+1 by omega]
    have x : walk p X (n+2*j+1+1)=window p t (j+1) 0 := by
      rw [walk,v]
      change step p (window p t j (delay b)) (cell p X (window p t j (delay b)))=_
      rw [u,r.1]
    exact ⟨x,more p m (by rw [v,x];exact r.2)⟩

theorem run {n : Nat} (h : Reed.empty t=false)
    (a : walk p X n=stamp t) (g : Grows p X n)
    (l : t<Reed.step p t (Reed.cell p panel X t)) :
    let y := n+2*depth p t+2
    walk p X y=stamp (Reed.step p t (Reed.cell p panel X t)) ∧ Grows p X y := by
  obtain ⟨e,f⟩ := across p h a g (Nat.le_refl _)
  obtain ⟨v,m⟩ := read p h (Nat.le_refl _) e f
  let b := cell p X (window p t (depth p t) 0)
  have u : cell p X (window p t (depth p t) (delay b))=(!b) := by
    rw [pair p s t _ (Nat.le_refl _) b,if_pos rfl]
  have x : walk p X (n+2*depth p t+1+1)=stamp (Reed.step p t (Reed.cell p panel X t)) := by
    rw [walk,v]
    change step p _ (cell p X (window p t (depth p t) (delay b)))=_
    rw [u,hit p h b]
    unfold b
    rw [found]
  exact ⟨x,more p m (by rw [v,x]; exact ordered p (range p t) (bound b).2.1 l)⟩

end Rule30.Penta.Sail
