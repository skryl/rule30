import Rule30.HiddenTileDrumAlarm

/-! Two low-valued launches. Both have a high cold reference bit. -/
namespace Rule30.HiddenTile.Drum

variable {x : Row} {a : Path} {j n t : Nat}

theorem First.after {s u : Nat} (h : First (run x s) u)
    (p : ∀ r<s, ¬alarm.fires (run x r)) : First x (s+u) := by
  rw [First,run_add]
  refine ⟨h.1,?_⟩
  intro r hr
  by_cases l : r<s
  · exact p r l
  have z := h.2 (r-s) (by omega)
  rwa [←run_add,show s+(r-s)=r by omega] at z

theorem State.later {q : Nat} (h : State x j q) {d : Nat} (v : q+d<7) :
    State (run x d) j (q+d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have g := (ih (by omega)).advance (by omega)
    rw [move,if_neg (by omega),Int.sub_zero,Nat.mod_eq_of_lt (by omega : q+d+1<7)] at g
    exact g

theorem State.delayed {q : Nat} (h : State x j q) (v : q<7) (p : 0<j) :
    First x (7*j-q) := by
  have g := (h.later (d:=6-q) (by omega)).advance (by omega)
  rw [show q+(6-q)=6 by omega,move,if_pos rfl,show (6+1)%7=0 by decide,
    show (↑j:Int)-1=↑(j-1) by omega] at g
  have r : State (run x (7-q)) (j-1:Nat) 0 := by
    rw [show 7-q=(6-q)+1 by omega,run];exact g
  rw [show 7*j-q=7-q+7*(j-1) by omega]
  apply r.first.after
  intro i l
  exact (h.later (d:=i) (by omega)).quiet (by omega) (by omega)

theorem lowTwo (h : Before x (field (7*n+2)) j) (pos : (j+n)%13=0)
    (b : x j=false) : State x j 2 := by
  refine ⟨false,?_⟩
  intro i hi
  by_cases v : i=j
  · subst i
    rw [b,Int.sub_self]
    decide
  rw [h _ (by omega),field,show (7*n+2)%7=2 by omega,show (7*n+2)/7=n by omega,
    repeatLane 2 (j:=i-j) (by omega)]
  by_cases q : i-j< -3
  · rw [front,if_pos q]
  rcases show i-j= -3 ∨ i-j= -2 ∨ i-j= -1 by omega with z|z|z <;> rw [z] <;> decide

theorem lowSix (h : Before x (field (7*n+6)) j) (pos : (j+n)%13=0)
    (b : x j=false) : State (step x) (↑j-1) 0 := by
  have p : Before (step x) (field (7*(n+1))) (↑j-1) := by
    rw [show 7*(n+1)=7*n+6+1 by omega,←advance]
    exact h.next ⟨by omega,by omega,by omega⟩
  apply arm p (by omega)
  rw [step,localRule,h _ (by omega),h _ (by omega),show (↑j:Int)-1+1=↑j by omega,b,
    field,field,show (7*n+6)%7=6 by omega,show (7*n+6)/7=n by omega,
    repeatLane 6 (i:=↑j-1-1+↑n) (j:= -2) (by omega),
    repeatLane 6 (i:=↑j-1+↑n) (j:= -1) (by omega)]
  decide

theorem negative (h : Until x a t) (p : ∀ i≤t, 0<a i)
    (v : t%7=2 ∨ t%7=6) (pos : (a t+t/7)%13=0) (b : run x t (a t)=false) :
    First x (7*(t/7+a t)) := by
  have l := p t (by omega)
  rw [show 7*(t/7+a t)=t+(7*a t-t%7) by omega]
  apply First.after _ (h.earlier fun i r => p i (by omega))
  rcases v with z|z
  · have q : Before (run x t) (field (7*(t/7)+2)) (a t) := by
      rw [show 7*(t/7)+2=t by omega]
      exact h.cut
    rw [z]
    exact (lowTwo q pos b).delayed (by omega) l
  have q : Before (run x t) (field (7*(t/7)+6)) (a t) := by
    rw [show 7*(t/7)+6=t by omega]
    exact h.cut
  have k := lowSix q pos b
  rw [show (↑(a t):Int)-1=↑(a t-1) by omega] at k
  rw [show 7*a t-t%7=1+7*(a t-1) by omega]
  apply First.after (s:=1) k.first
  intro i r
  rw [show i=0 by omega,run]
  exact h.cut.silent (by omega)

end Rule30.HiddenTile.Drum
