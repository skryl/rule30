import Rule30.CompassGrowthCounterTableFastRay

/-!
Every ordinary instruction uses an address strictly below the previous
one. Thus any single edit at the completed output of an ordinary visit
is detected immediately, even on a degenerate decrement or a halt.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
open Ruler (frame)
open Scale.Fresh (Ready single)
open HeadContact (Train)

variable {k : Nat} (p : Program k)

def Indexed (k : Nat) (u : Window) : Prop :=
  ∃ n, u.width.log2/4=n+1 ∧ (u.field k).ray=single.train.ray n

theorem positioned (u : Window) (w : Nat) (c : State k)
    (e : u.width=(reference p w c).bound) : Indexed k u := by
  obtain ⟨a,j,_⟩ := index p w c
  rw [Indexed,Window.field,e]
  exact ⟨_,a,j⟩

theorem first (c : State k) : Indexed k (initial p c) := by
  have e : reference p 0 c=initial p c := by
    rw [reference,show offset k 0 (total c)=0 by
      unfold offset level
      rw [show (0:Nat).log2=0 by have := Nat.log2_le_self 0;omega]
      omega,origin,Ruler.origin]
    rfl
  apply positioned p _ 0 c
  rw [e]
  exact measured (ready p (w:=0) single c) (Nat.le_refl _)

theorem later (v : Window) (h : Ready v.data (-↑v.width))
    (a : accepts p v=true) : Indexed k (move p v) := by
  have z := h.after (jump p v)
  rw [show -(v.width:Int)-2*↑(jump p v)= -↑(v.width+2*jump p v:Nat) by omega] at z
  have e : (move p v).width=v.width+2*jump p v := measured z (Nat.le_refl _)
  apply positioned p _ v.width (relay p v)
  rw [e,(measured_at p _ _).2,jump,if_pos a]
  rw [accepts,decide_eq_true_iff] at a
  have b := after p v.width (relay p v)
  omega

theorem indexed (c : State k) (n : Nat) : Indexed k (state p (initial p c) n) := by
  cases n with
  | zero => exact first p c
  | succ n =>
    have g := (trajectory (installed p c) n).1
    rw [state,Stop.successor]
    exact later p _ (post_ready g) (loop p c n).2.1

theorem lower {u v : Window} (i : Indexed k u) (l : u.width≤v.width) :
    cut p v<(u.field k).ray := by
  obtain ⟨n,y,f⟩ := i
  have b : u.width.log2≤v.width.log2 := by
    by_cases e : u.width=0
    · rw [e,show (0:Nat).log2=0 by have := Nat.log2_le_self 0;omega]
      omega
    apply (Nat.le_log2 (show v.width≠0 by omega)).mpr
    exact Nat.le_trans ((Nat.le_log2 e).mp (Nat.le_refl _)) l
  obtain ⟨_,j,e⟩ := index p v.width (relay p v)
  rw [cut,j,f]
  have z := single.train.increasing (show n<
    2*offset k v.width (total (relay p v))+level k (total (relay p v)) by omega)
  unfold Train.ray
  omega

theorem rejected (c : State k) (n : Nat) :
    let u := state p (initial p c) n
    let v := post u
    let w := setBit p u (!signal p u)
    accepts p v=true ∧ accepts p w=false ∧ jump p w=travel p w := by
  let u := state p (initial p c) n
  let w := setBit p u (!signal p u)
  have h : Holds p (source p c n) u := (trajectory (installed p c) n).1
  have d : accepts p w=true ↔ output p u<cut p w :=
    detected h (stays (installed p c) (mounted p c) n)
  have f : w.width=u.width+2 := (h.recovered (!signal p u)).1
  have y : cut p w<(u.field k).ray := lower p (indexed p c n) (by omega)
  obtain ⟨i,a⟩ := h
  have z := a.marker.order
  have j : ¬accepts p w=true := by
    rw [d,a.port]
    split <;> omega
  refine ⟨(loop p c n).2.1,Bool.eq_false_iff.mpr j,?_⟩
  change jump p w=_
  rw [jump,if_neg j]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
