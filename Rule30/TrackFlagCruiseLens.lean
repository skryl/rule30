import Rule30.TrackFlagCruiseMotion

/-! Infer the displacement between consecutive views. Every visible
misalignment has an earlier witness in the backwards light cone. -/
namespace Rule30.TrackFlag.Glide.Cruise
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2300000

def moves : List Int := [0,1,2]
def possible (old now : Row) (v : Int) :=
  (List.range 15).all fun j =>
    let i := (j:Int)-2
    now i == step old (v+i)
def only (old now : Row) (v : Int) :=
  moves.all fun j => (j==v) || !possible old now j
def lens (old now : Row) := moves.find? (only old now)
def view (p : CTS.Program) (x : Row) (t : Nat) : Row := fun i => run x t (path p t+i)
def observed (p : CTS.Program) (x : Row) (t : Nat) :=
  lens (view p x (t-1)) (view p x t)

def visible (p : CTS.Program) (x : Row) (t : Nat) (a b : Int) : Prop :=
  ∀j : Int, -2≤j → j≤2 → j≠0 →
    ∃i : Int,a≤i ∧ i≤b ∧ view p x t i≠view p x t (i+j)

variable {p : CTS.Program} {t u e d : Nat} {x : Row} {w : Word} {v a b : Int}

theorem memory (g : 0<t) (x : Row) (i : Int) :
    view p x t i=step (view p x (t-1)) (velocity p t+i) := by
  cases t with
  | zero => omega
  | succ t =>
    simp only [Nat.add_sub_cancel,step,view,run,velocity]
    rw [show path p t+(path p (t+1)-path p t+i-1)=path p (t+1)+i-1 by omega,
      show path p t+(path p (t+1)-path p t+i)=path p (t+1)+i by omega,
      show path p t+(path p (t+1)-path p t+i+1)=path p (t+1)+i+1 by omega]

theorem past (g : 0<t) (h : visible p x t a b) :
    visible p x (t-1) (a-1) (b+3) := by
  intro j r l k
  obtain ⟨i,hi,u,d⟩ := h j r l k
  have q := bounded p t g
  apply Classical.byContradiction
  intro f
  have y (m : Int) (lo : a-1≤m) (hi : m≤b+3) :
      view p x (t-1) m=view p x (t-1) (m+j) :=
    Classical.byContradiction (fun e => f ⟨m,lo,hi,e⟩)
  apply d
  rw [memory g,memory g,step,step,
    y (velocity p t+i-1) (by omega) (by omega),y (velocity p t+i) (by omega) (by omega),
    y (velocity p t+i+1) (by omega) (by omega)]
  rw [show velocity p t+i-1+j=velocity p t+(i+j)-1 by omega,
      show velocity p t+i+j=velocity p t+(i+j) by omega,
      show velocity p t+i+1+j=velocity p t+(i+j)+1 by omega]

theorem realMove (g : 0<t) : velocity p t∈moves := by
  have h := bounded p t g
  simp only [moves,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem compatible (p : CTS.Program) (x : Row) (g : 0<t) :
    possible (view p x (t-1)) (view p x t) (velocity p t)=true := by
  rw [possible,List.all_eq_true]
  exact fun j _ => beq_iff_eq.mpr (memory g x _)

theorem sound (g : 0<t) (h : observed p x t=some v) :
    velocity p t=v := by
  have c := List.find?_some h
  rw [only,List.all_eq_true] at c
  have r := c _ (realMove (p:=p) g)
  rwa [compatible _ _ g,Bool.not_true,Bool.or_false,beq_iff_eq] at r

theorem identified (g : 0<t) (h : visible p x t a b) (l : -2≤a) (u : b≤12) :
    observed p x t=some (velocity p t) := by
  have f : only (view p x (t-1)) (view p x t) (velocity p t)=true := by
    rw [only,List.all_eq_true]
    intro j k
    by_cases e : j=velocity p t
    · rw [e,beq_self_eq_true,Bool.true_or]
    simp only [moves,List.mem_cons,List.not_mem_nil,or_false] at k
    have y := bounded p t g
    obtain ⟨i,r,m,d⟩ := h (j-velocity p t) (by omega) (by omega) (by omega)
    rw [Bool.or_eq_true]
    right
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro c
    rw [possible,List.all_eq_true] at c
    have z := c (i+2).toNat (List.mem_range.mpr (by omega))
    rw [beq_iff_eq,show (↑(i+2).toNat:Int)-2=i by omega] at z
    apply d
    rw [z,memory g x (i+(j-velocity p t)),
      show velocity p t+(i+(j-velocity p t))=j+i by omega]
  cases w : observed p x t with
  | none => exact False.elim (List.find?_eq_none.mp w _ (realMove (p:=p) g) f)
  | some v => rw [sound g w]

end Rule30.TrackFlag.Glide.Cruise
