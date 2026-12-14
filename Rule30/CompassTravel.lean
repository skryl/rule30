import Rule30.CompassStock

/-!
A count of zero is a leftward signal. Every positive count is a
rightward signal. Its distance behind the left trajectory measures
the count in units of 202 sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass
open Ruler

variable {x y : Row} {a b : Int} {n m t c : Nat} {s : Form} {v : Bool}

theorem Clean.join (h : Clean x t n a) (u : Clean (frame x n) (t+n) m b)
    (le : b≤a) : Clean x t (n+m) b := by
  intro k hk j hj
  by_cases lt : k<n
  · exact h _ lt j (by omega)
  have d := u (k-n) (by omega) j hj
  rwa [← add,show n+(k-n)=k by omega,show t+n+(k-n)=t+k by omega] at d

theorem Lane.early (h : Lane s y t b) (j : Int) (lo : j<b) :
    y j=stock t j := by simpa using h.2.2 j lo

theorem Lane.left (h : Lane .left x t a) (k : Nat) :
    Lane .left (frame x (41*k)) (t+41*k) (a-47*k) ∧
    Clean x t (41*k) (a-47*k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,origin,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact ⟨h,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
    obtain ⟨g,f⟩ := Leg.travel .stayLeft ih.1
    change Lane .left (frame (frame x (41*k)) 41) (t+41*k+41) (a-47*k-47) at g
    change Clean (frame x (41*k)) (t+41*k) 41 (a-47*k-47) at f
    rw [← add] at g
    rw [show 41*(k+1)=41*k+41 by omega,← Nat.add_assoc,
        show a-47*↑(k+1:Nat)=a-47*k-47 by omega]
    exact ⟨g,ih.2.join f (by omega)⟩

theorem Lane.right (h : Lane .right x t a) (k : Nat) :
    Lane .right (frame x (10*k)) (t+10*k) (a-9*k) ∧
    Clean x t (10*k) (a-9*k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,origin,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact ⟨h,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
    obtain ⟨g,f⟩ := Leg.travel .stayRight ih.1
    change Lane .right (frame (frame x (10*k)) 10) (t+10*k+10) (a-9*k-9) at g
    change Clean (frame x (10*k)) (t+10*k) 10 (a-9*k-9) at f
    rw [← add] at g
    rw [show 10*(k+1)=10*k+10 by omega,← Nat.add_assoc,
        show a-9*↑(k+1:Nat)=a-9*k-9 by omega]
    exact ⟨g,ih.2.join f (by omega)⟩

def form (c : Nat) : Form := if c=0 then .left else .right

def gap (c : Nat) : Int := if c=0 then 0 else 202*c-5

def update (v : Bool) (c : Nat) : Nat :=
  if v then (if c=0 then 1 else 0)
  else (if c=0 then 0 else c+1)

def Record (c : Nat) (y : Row) : Prop :=
  (∀ j, 0≤j → j<gap c → y j=stock 0 j) ∧ Head (form c) y (gap c)

def full (v : Bool) (y : Row) : Row := fun j =>
  if j<0 then stock 0 j ^^ (v && decide (j+1=0)) else y j

theorem gap_nonneg (c : Nat) : 0≤gap c := by unfold gap;split <;> omega

theorem Record.zero (h : Record c y) : y 3=decide (c=0) := by
  by_cases e : c=0
  · subst c
    exact (h.2.1 3 (by decide)).trans (by decide)
  rw [h.1 _ (by decide) (by rw [gap,if_neg e];omega),decide_eq_false e]
  decide

theorem Record.positive (h : Record c y) (ne : c≠0) :
    y (202*c-2)=false ∧ stock 0 (202*c-2)=true := by
  obtain ⟨_,h⟩ := h
  rw [form,gap,if_neg ne,if_neg ne] at h
  constructor
  · rw [show (202:Int)*↑c-2=202*↑c-5+↑(3:Nat) by omega,h.1 3 (by decide)]
    decide
  · rw [stock,bit.same (j:=93) (by omega)]
    decide

theorem Record.copy (h : Record c y) (e : ∀ j, 0≤j → x j=y j) : Record c x := by
  have lo := gap_nonneg c
  refine ⟨fun j hj lt => (e j hj).trans (h.1 _ hj lt),?_,?_⟩
  · intro i hi
    rw [e _ (by omega),h.2.1 i hi]
  obtain ⟨i,lt,u⟩ := h.2.2
  exact ⟨i,lt,fun j hj => (e _ (by omega)).trans (u j hj)⟩

theorem Record.noKick (h : Record c y) : Lane (form c) (full false y) 0 (gap c) := by
  refine ⟨?_,(h.copy (x:=full false y) (fun j hj => if_neg (by omega))).2,?_⟩
  · unfold Aligned form gap
    split <;> simp [Form.phase] <;> omega
  · intro j hj
    simp only [full,Bool.false_and,Bool.xor_false]
    split
    · rfl
    exact h.1 j (by omega) hj

theorem Record.turn (h : Record 0 y) : Before true .left (full true y) 0 0 := by
  refine ⟨by unfold Aligned;decide,(h.copy (x:=full true y) (fun j hj => if_neg (by omega))).2,?_⟩
  intro j lo
  exact if_pos lo

set_option maxRecDepth 4000 in
theorem Record.restart (h : Record c y) (ne : c≠0) :
    Before true .bare (full true y) 0 0 := by
  refine ⟨by unfold Aligned;decide,⟨?_,⟨0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩⟩,
    fun j lo => if_pos lo⟩
  have table (i : Fin 99) : stock 0 i.val=Form.bare.word.testBit i.val := by
    decide +revert +kernel
  intro i hi
  change i<99 at hi
  rw [full,if_neg (by omega),h.1 _ (by omega) (by rw [gap,if_neg ne];omega),Int.zero_add]
  exact table ⟨i,hi⟩

theorem Record.run (h : Record c y) (v : Bool) :
    Lane (form (update v c)) (frame (full v y) 820) 820 (gap (update v c)-940) ∧
    Clean (full v y) 0 820 (gap (update v c)-940) := by
  by_cases z : c=0
  · subst c
    cases v with
    | false => exact Lane.left (a:=0) h.noKick 20
    | true =>
      obtain ⟨u,f⟩ := Leg.travel .turnRight h.turn
      obtain ⟨g,d⟩ := Lane.right u 78
      rw [← add] at g
      exact ⟨g,f.join d (by decide)⟩
  cases v with
  | false =>
    have a := h.noKick
    rw [form,gap,if_neg z,if_neg z] at a
    have q := a.right 82
    rw [update,if_neg (by decide),if_neg z,form,gap,if_neg (by omega),if_neg (by omega),
        show (202:Int)*↑(c+1:Nat)-5-940=202*↑c-5-9*↑(82:Nat) by omega]
    exact q
  | true =>
    obtain ⟨u,f⟩ := Leg.travel .startLeft (h.restart z)
    obtain ⟨g,d⟩ := Lane.left u 9
    rw [← add] at g
    rw [update,if_pos rfl,if_neg z]
    exact ⟨g,f.join d (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass
