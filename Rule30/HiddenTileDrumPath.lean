import Rule30.HiddenTileDrumFront

/-! The edge between a source and the western field may move.
A stationary edge checks only one bit, and only when its western
neighbor is low. A rightward step needs one additional OR. -/
namespace Rule30.HiddenTile.Drum

def Before (x y : Row) (j : Int) := ∀ i<j, x i=y i

def Gate (x y : Row) (j k : Int) :=
  k≤j+1 ∧ (j≤k → y (j-1)=false → x j=y j) ∧
    (j<k → (x j || x (j+1))=(y j || y (j+1)))

abbrev Path := Nat → Nat

def pass (x : Row) (a : Path) (t : Nat) :=
  Gate (run x t) (field t) (a t) (a (t+1))

def Until (x : Row) (a : Path) (t : Nat) :=
  Before x (field 0) (a 0) ∧ ∀ r<t, pass x a r

variable {x y : Row} {a : Path} {j k : Int} {t : Nat}

theorem Before.next (h : Before x y j) (g : Gate x y j k) :
    Before (step x) (step y) k := by
  intro i hi
  rw [step,step,localRule,localRule]
  have l := g.1
  rw [h _ (by omega)]
  by_cases p : i=j
  · subst i
    rw [g.2.2 hi]
  rw [h _ (by omega)]
  by_cases q : i+1=j
  · rw [q,show i=j-1 by omega]
    cases z : y (j-1) with
    | false => rw [g.2.1 (by omega) z]
    | true => simp
  rw [h _ (by omega)]

theorem Until.cut (h : Until x a t) : Before (run x t) (field t) (a t) := by
  induction t with
  | zero => exact h.1
  | succ t ih =>
    rw [run,←advance]
    exact (ih ⟨h.1,fun i l => h.2 i (by omega)⟩).next (h.2 t (by omega))

theorem Before.silent (h : Before x (field t) j) (p : 0<j) : ¬alarm.fires x := by
  rw [firing,Mark,h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]
  exact quiet t

theorem Until.earlier (h : Until x a t) (p : ∀ i<t, 0<a i) :
    ∀ i<t, ¬alarm.fires (run x i) := by
  intro i hi
  have u : Until x a i := ⟨h.1,fun r l => h.2 r (by omega)⟩
  exact u.cut.silent (by have := p i hi;omega)

theorem never (v : Before x (field 0) (a 0)) (p : ∀ i, 0<a i)
    (q : ∀ t, pass x a t) : ¬alarm.eventually x := by
  rintro ⟨t,h⟩
  have u : Until x a t := ⟨v,fun r _ => q r⟩
  exact u.cut.silent (by have := p t;omega) h

theorem arm {n : Nat} (h : Before x (field (7*n)) j) (pos : (j+↑n)%13=0)
    (b : x j=true) : State x j 0 := by
  refine ⟨false,?_⟩
  intro i hi
  by_cases v : i=j
  · subst i
    rw [b,Int.sub_self]
    decide
  rw [h _ (by omega),field,show 7*n%7=0 by omega,show 7*n/7=n by omega,
    repeatLane 0 (j:=i-j) (by omega)]
  by_cases q : i-j< -3
  · rw [front,if_pos q]
  rcases show i-j= -3 ∨ i-j= -2 ∨ i-j= -1 by omega with z|z|z <;> rw [z] <;> decide

end Rule30.HiddenTile.Drum
