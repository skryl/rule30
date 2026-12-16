import Rule30.CompassQueueFlareReelTwinPressDouble

/-! At any fixed late command, perform exactly the same two assignments on all three productive inputs. The first missed high occurs at the next low contact exactly if the edited high exhausts the actual source state. On two pairs an arbitrarily late second identical write exhausts the surviving pair. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

def count (a b : Bool) := [a,b].count true

theorem ready (h : true ∈ [a,b]) (k : Nat) :
    Switch (lane a b) (pairTime k) (count a b-1) := by
  cases a <;> cases b
  · simp at h
  · exact (single (by decide : false≠true) k).switch
  · exact (single (by decide : true≠false) k).switch
  exact double_switch both k

theorem physical (h : allowed [a,b] j) : inspect (lane a b) j=source [a,b] j := by
  by_cases e : j<8
  · exact (early _ _ e).1
  by_cases g : j=8
  · subst j
    have u : source [a,b] 8=low (live ([a,b].count true)) := surviving _
    rw [inspect,show stamp 8=17 by rfl,eight,u]
  have z := h.resolve_left (by simp;omega)
  have l : 2*[a,b].length≤j/2 := by simp;omega
  have d : [a,b].count true=count a b-1+1 := by
    have p := List.count_pos_iff.mpr z
    unfold count;omega
  have r := ready z ((j-8)/2)
  rw [inspect,stamp,if_neg e,unpack h,view,final l,stable l,d]
  by_cases p : j%2=0
  · rw [if_pos p,p,Nat.add_zero];exact r.1
  rw [if_neg p,show j%2=1 by omega]
  exact r.2.1

theorem measured (e : j≤8+2*k) : stamp j≤pairTime k := by
  rw [stamp]
  split
  · rename_i h
    have a := (bounds ⟨j,h⟩).2.1
    dsimp only at a
    unfold pairTime;omega
  unfold pairTime;omega

theorem unaltered (h : true ∈ [a,b]) (e : j≤8+2*k) :
    inspect (cut (lane a b) (pairTime k)) j=source [a,b] j := by
  rw [←physical (.inr h)]
  exact view_copy (fun _ l => untouched _ (Nat.le_trans l (measured e)))

theorem release (h : true ∈ [a,b]) (k : Nat) :
    let g := cut (lane a b) (pairTime k)
    let j := 8+2*k
    let n := count a b-1
    inspect g (j+1)=high (false::live n) ∧
    inspect g (j+2)=low (live n) ∧
    Spool.Next (inspect g (j+1)) (inspect g (j+2)) := by
  dsimp only
  have r := ready h k
  have u : stamp (8+2*k+1)=pairTime k+1 := by unfold stamp pairTime;split <;> omega
  have v : stamp (8+2*k+2)=pairTime k+22 := by unfold stamp pairTime;split <;> omega
  rw [inspect,inspect,u,v]
  exact ⟨r.2.2.2.2.1,r.2.2.2.2.2.2,r.steps.2.2⟩

theorem dichotomy (h : true ∈ [a,b]) (k : Nat) :
    let g := cut (lane a b) (pairTime k)
    (count a b=1 ∧ Hit (Latch.beat g) (pairTime k+22)) ∨
    (count a b=2 ∧ One g (pairTime k+22)) := by
  cases a <;> cases b
  · simp at h
  · exact .inl ⟨rfl,(single (by decide : false≠true) k).hit⟩
  · exact .inl ⟨rfl,(single (by decide : true≠false) k).hit⟩
  exact .inr ⟨rfl,installed both k⟩

theorem result (h : true ∈ [a,b]) (k : Nat) :
    let f := lane a b
    let s := pairTime k
    let g := cut f s
    let y := inspect g (8+2*k+1)
    f (s+1) 9=true ∧ g (s+1) 9=false ∧ g (s+1) 13=true ∧
    (∀j,j≤8+2*k → inspect g j=source [a,b] j) ∧
    Spool.Next y (inspect g (8+2*k+2)) ∧
    ((∃t,double (Latch.beat g) t) ↔ CTS.halted (CTS.next y)) ∧
    (CTS.halted (CTS.next y) → First (double (Latch.beat g)) (s+22)) ∧
    (¬CTS.halted (CTS.next y) → Quiet (Latch.beat g)) := by
  dsimp only
  have q := release h k
  dsimp only at q
  have u := ready h k
  refine ⟨u.2.2.1,u.2.2.2.2.2.1,by rw [pressed];rfl,fun _ l => unaltered h l,q.2.2,?_⟩
  rw [q.2.2.2,q.2.1]
  rcases dichotomy h k with ⟨e,v⟩|⟨e,v⟩
  · rw [e]
    exact ⟨⟨fun _ => rfl,fun _ => ⟨_,v.first.1⟩⟩,fun _ => v.first,fun g => False.elim (g rfl)⟩
  rw [e]
  have z : ¬CTS.halted (low (live (2-1))) := by intro l;cases l
  exact ⟨⟨fun ⟨t,w⟩ => False.elim (v.1.absent t w),fun g => False.elim (z g)⟩,
    fun g => False.elim (z g),fun _ => v.1⟩

theorem second (k m : Nat) :
    let g := cut (lane true true) (pairTime k)
    let s := pairTime (k+1+m)
    One g s ∧ Switch g s 0 ∧ First (double (Latch.beat (cut g s))) (s+22) := by
  have h := (installed both k).repeat m
  rw [show pairTime k+22+22*m=pairTime (k+1+m) by unfold pairTime;omega] at h
  exact ⟨h,h.switch,h.hit.first⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press
