import Rule30.PentaVeilSlot
import Rule30.PentaVeilBoot

/-! Begin at date zero for every input. The same recurrence handles
the length probes and every subsequent live command. -/
namespace Rule30.Penta.Veil.Boot
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def request (q : Panel) (x : Row) (t : Nat) :=
  q.after x t (q.tap (ray (width (t+2)-1)))

def step (p : CTS.Program) (q : Panel) (x : Row) (t : Nat) :=
  if t%8=0 then if request q x t then t+2 else 8*t+16
  else advance p q x t

def walk (p : CTS.Program) (q : Panel) (x : Row) : Nat → Nat
  | 0 => 0
  | i+1 => step p q x (walk p q x i)

theorem offset (i : Nat) : seek i+2=start (i+1) := by
  rw [seek,start,rep];omega

theorem carry (i : Nat) : 8*seek i+16=seek (i+1) := by
  rw [seek,seek,rep];omega

theorem quiet (i : Nat) : seek i%8=0 := by rw [seek];omega

theorem size_start (m : Nat) : width (start m)=m := by
  have g := parse m 0 (fun _ => false) (List.replicate m false) (by simp)
  have e := begin_at (fun _ => false) (List.replicate m false)
  rw [List.length_replicate] at e
  rw [e,List.length_replicate,Nat.zero_add] at g
  exact g.2.1

theorem busy (m k : Nat) (M : Key) (w : List Bool) (h : w≠[]) :
    face m k M w%8 ≠ 0 := by
  cases k with
  | zero =>
    obtain ⟨d,v,rfl⟩ := List.exists_cons_of_ne_nil h
    rw [face,paint,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (fresh ..).2]
    exact Nat.ne_of_gt (fresh ..).1
  | succ k =>
    rw [face,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (used ..).2]
    exact Nat.ne_of_gt (used ..).1

variable (p : CTS.Program) (q : Panel) (w : List Bool)

theorem known : Loaded q w (seed q w) := calibrated q w

theorem literal (x : Row) (t : Nat) : request q x t =
    run x (q.P*t) (q.tap (ray (width (t+2)-1))+↑(q.P*t)) := rfl

theorem answer (i : Nat) (h : i<w.length) :
    request q (board q w) (seek i)=last w.length i := by
  rw [request,offset,size_start,Nat.add_sub_cancel]
  exact signal _ _ _ h

theorem seek_step (i : Nat) (h : i<w.length) :
    walk p q (board q w) i=seek i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk,ih (by omega),step,if_pos (quiet i),answer q w i (by omega),
      last,decide_eq_false (by omega),if_neg (by decide),carry]

theorem entrance (h : w≠[]) :
    walk p q (board q w) w.length=start w.length := by
  have a := List.length_pos_iff.mpr h
  obtain ⟨i,z⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a)
  rw [z,walk,seek_step p q w i (by omega),step,if_pos (quiet i),
    answer q w i (by omega),last,decide_eq_true (by omega),if_pos rfl,offset]

theorem hit (k : Nat) (h : line p w k≠[]) :
    walk p q (board q w) (w.length+k)=opening p q (board q w) w.length k ∧
      walk p q (board q w) (w.length+k)%8≠0 := by
  induction k with
  | zero =>
    change w≠[] at h
    rw [Nat.add_zero,entrance p q w h]
    refine ⟨rfl,?_⟩
    rw [←begin_at (fun _ => false) w]
    exact busy _ _ _ _ h
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (earlier_live p w (k+1) h k (by omega))
    rw [←Nat.add_assoc,walk,step,if_neg b,a,←opening]
    refine ⟨rfl,?_⟩
    rw [board,(certified p q w (known q w) _ (earlier_live p w _ h)).2]
    exact busy _ _ _ _ h

theorem observe (k : Nat) (h : line p w k≠[]) :
    let t := walk p q (board q w) (w.length+k)
    t%8≠0 ∧ cursor t=k ∧ head q (board q w) t=(line p w k).head?.getD false := by
  obtain ⟨a,b⟩ := hit p q w k h
  refine ⟨b,?_⟩
  rw [a]
  exact ⟨(layout p q w (known q w) k (earlier_live p w k h)).1,
    read_phase p q w (known q w) _ h⟩

theorem increases (live : ∀k,line p w k≠[]) (i : Nat) :
    walk p q (board q w) i<walk p q (board q w) (i+1) := by
  by_cases l : i<w.length
  · rw [walk,seek_step p q w i l,step,if_pos (quiet i)]
    split <;> omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [Nat.add_assoc,(hit p q w k (live _)).1,(hit p q w (k+1) (live _)).1]
  have e := order p q w (known q w) k (live _)
  exact Nat.lt_of_lt_of_le e.1 e.2.1

end Rule30.Penta.Veil.Boot
