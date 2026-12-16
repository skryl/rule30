import Rule30.QueueDialReach

/-! The tap bits are a complete phase counter. Every prescribed
finite vector appears, even on any live board. Timing and permanent
veto therefore require different information. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Reach
open Fast (Clock)
open Ruler (frame)

def build (c : Clock) (w : Nat → Bool) : Nat → Nat
 | 0 => 0
 | j+1 =>
   let n := build c w j
   if c.row n (c.tap j)=w j then n else n+2^j

variable (c : Clock)

theorem realizes (w : Nat → Bool) (j : Nat) :
    build c w j<2^j ∧ ∀i<j,c.row (build c w j) (c.tap i)=w i := by
  induction j with
  | zero => exact ⟨by simp [build],fun i u => by omega⟩
  | succ j ih =>
    rw [build,Nat.pow_succ]
    split
    · rename_i h
      refine ⟨by omega,?_⟩
      intro i u
      by_cases l : i=j
      · rw [l];exact h
      exact ih.2 i (by omega)
    rename_i h
    refine ⟨by omega,?_⟩
    intro i u
    by_cases l : i=j
    · rw [l]
      have r := (c.front (build c w j) j).1
      exact (show ∀a b d : Bool,a≠b → b≠d → a=d by decide) _ _ _ r h
    rw [(c.front _ j).2 _ (c.decreasing (by omega))]
    exact ih.2 _ (by omega)

def view (j : Nat) (x : Row) : Fin j → Bool := fun i => x (c.tap i.val)

theorem everywhere (j : Nat) (F : (Fin j → Bool) → Prop) (v : Fin j → Bool)
    (h : F v) :
    ∃t<slot c j,F (view c j (frame c.x t)) := by
  let w := fun i => if g : i<j then v ⟨i,g⟩ else false
  obtain ⟨l,r⟩ := realizes c w j
  refine ⟨c.P*build c w j,Nat.mul_lt_mul_of_pos_left l c.positive,?_⟩
  have e : view c j (frame c.x (c.P*build c w j))=v := by
    funext i
    change c.row (build c w j) (c.tap i.val)=_
    rw [r _ i.isLt]
    simp [w,i.isLt]
  rwa [e]

theorem noShield (a : Clock) (j : Nat) (F : (Fin j → Bool) → Prop)
    (t : Nat) (h : F (view a j (frame a.x t))) :
    ∃u<slot c j,F (view c j (frame c.x u)) := everywhere c j F _ h

def pins (j t : Nat) (x : Movie) := view c (j+1) (x 0)=view c (j+1) (frame c.x t)

theorem sparse (h : c.P=1) (j t : Nat) (l : t<slot c (j+1)) :
    first c (pins c j t) t := by
  refine ⟨rfl,?_⟩
  intro s u f
  let a := Gray.index (t-s-1)
  obtain ⟨m,e⟩ := Gray.boundary (t-s-1)
  have v : 2^a*(2*m+1)=t-s := by rw [←e,Nat.sub_add_cancel (by omega)]
  have b : a<j+1 := by
    by_cases q : a<j+1
    · exact q
    have r := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show j+1≤a by omega)
    have y := Nat.le_mul_of_pos_right (2^a) (by omega : 0<2*m+1)
    rw [slot,h,Nat.one_mul] at l
    omega
  have g := congrFun f ⟨a,b⟩
  have z := oddShift c a s m
  rw [slot,h,Nat.one_mul,v,show s+(t-s)=t by omega] at z
  exact z g.symm

theorem limit (j t : Nat) {F : Movie → Prop} (g : first c F t)
    (a : above (c.tap j) F) : t<slot c j := by
  by_cases h : t<slot c j
  · exact h
  exact False.elim <| needed c j (by omega) g a

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Reach
