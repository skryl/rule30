import Rule30.QueueVetoCarryReader

/-! The same queue invariant now holds at every command. No bound by
the retained prefix, current width or selected slot occurs here. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
open Penta.Veil (rank period base off Key readAt cursor width origin drop tail paint face
  parse issue fee front due digit)
namespace Reader

open Penta.Veil (Compatible earlier_live)
variable (p : CTS.Program) (c : Fast.Clock) (w : Word)

theorem times (t : Nat) (l : origin t≤width t) (r : cursor t<width t) (b : t<8^(width t)) :
    t<readAt t ∧ readAt t≤advance p c t ∧
    (0<(write p c t).length →
      readAt t<due (origin t) (width t) (write p c t).length ∧
      due (origin t) (width t) (write p c t).length<advance p c t) := by
  have h : 0<8^(cursor t) := Nat.pow_pos (by decide)
  have a : 8^cursor t≤8^cursor t*fee (front t) := by rw [fee];split <;> omega
  rw [advance,readAt]
  refine ⟨by omega,by omega,fun u => ⟨Penta.Veil.earlier _ _ _ _ _ l r b u,?_⟩⟩
  have g := Penta.Veil.later _ _ (keyAt c (origin t) (width t) (write p c t).length)
    (write p c t) l u
  exact Nat.lt_of_lt_of_le g (Nat.le_add_left ..)

variable (known : Loaded c w)
include known

theorem schedule (k : Nat) (u : ∀i<k,line p w i≠[]) :
    Compatible w.length k (mask c w.length) (line p w k) ∧
      opening p c w.length k=face w.length k (mask c w.length) (line p w k) := by
  induction k with
  | zero =>
    change Compatible w.length 0 _ w ∧ Penta.Veil.start w.length=face w.length 0 _ w
    refine ⟨⟨by omega,?_⟩,(Penta.Veil.begin_at _ _).symm⟩
    intro i h
    rw [Nat.zero_add] at h ⊢
    rw [List.getElem?_eq_getElem h,known i h]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (fun i l => u i (by omega))
    obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil (u k (by omega))
    rw [e] at a b
    rw [Penta.Veil.update p w k d v e,opening,b]
    exact ⟨a.next _,changes c p _ _ d v a.1 a.head⟩

theorem layout (k : Nat) (u : ∀i<k,line p w i≠[]) :
    let t := opening p c w.length k
    cursor t=k ∧ width t=k+(line p w k).length ∧ origin t=w.length ∧ t<8^(width t) := by
  obtain ⟨a,b⟩ := schedule p c w known k u
  obtain ⟨f,g,j⟩ := parse _ _ (mask c w.length) _ a.1
  dsimp only
  rw [b,g]
  exact ⟨f,rfl,j,Penta.Veil.small ..⟩

theorem read (k : Nat) (h : line p w k≠[]) :
    head c (opening p c w.length k)=(line p w k).head?.getD false := by
  obtain ⟨a,b⟩ := schedule p c w known k (earlier_live p w k h)
  obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil h
  rw [e] at a b
  rw [b,e]
  exact physical _ _ _ _ _ a.1 a.head

theorem order (k : Nat) (h : line p w k≠[]) :
    let t := opening p c w.length k
    let z := opening p c w.length (k+1)
    t<readAt t ∧ readAt t≤z ∧
    (0<(write p c t).length →
      readAt t<due (origin t) (width t) (write p c t).length ∧
      due (origin t) (width t) (write p c t).length<z) := by
  have v := earlier_live p w k h
  have r := (schedule p c w known k v).1.1
  obtain ⟨a,b,u,g⟩ := layout p c w known k v
  have z := List.length_pos_iff.mpr h
  exact times p c _ (by rw [u,b];exact r) (by rw [a,b];omega) g

theorem increasing (i k : Nat) (h : line p w k≠[]) (l : i≤k) :
    opening p c w.length i≤opening p c w.length k := by
  induction k with
  | zero => simp [show i=0 by omega]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le l with rfl|r
    · exact Nat.le_refl _
    have v := earlier_live p w (k+1) h k (by omega)
    have a := order p c w known k v
    exact Nat.le_trans (ih v (by omega)) (Nat.le_trans (Nat.le_of_lt a.1) a.2.1)

theorem stored (k i : Nat) (d : Bool) (u : Word) (h : line p w k=d::u)
    (b : i<(issue p k d).length) :
    let t := opening p c w.length k
    let e := k+(d::u).length
    let v := issue p k d
    let a := due w.length e v.length
    let z := opening p c w.length (e+i)
    let j := c.tap (rank (e+i))
    write p c t=v ∧ readAt t<a ∧ a<z ∧ z<readAt z ∧
      c.row a j=mask c w.length (e+i) ∧ c.row (readAt z) j=v[i] := by
  have live : line p w k≠[] := by simp [h]
  have v := earlier_live p w k live
  have g := (schedule p c w known k v).1.1
  rw [h] at g
  obtain ⟨a,z,f,_⟩ := layout p c w known k v
  rw [h] at z
  have y : write p c (opening p c w.length k)=issue p k d := by
    rw [write,a,read p c w known k live,h];rfl
  have eq := Penta.Veil.back p w k d u h i b
  have l : line p w (k+(d::u).length+i)≠[] := by
    intro e
    rw [e] at eq
    contradiction
  have growth := increasing p c w known (k+1) _ l (by simp;omega)
  have j := (order p c w known k live).2.2
  rw [y,f,z] at j
  obtain ⟨j₁,j₂⟩ := j (Nat.zero_lt_of_lt b)
  refine ⟨y,j₁,Nat.lt_of_lt_of_le j₂ growth,(order p c w known _ l).1,
    measured c _ _ _ _ g b,?_⟩
  have v' := read p c w known _ l
  rw [eq,head,(layout p c w known _ (earlier_live p w _ l)).1] at v'
  exact v'

end Reader

end Rule30.QueueVeto.Carry
