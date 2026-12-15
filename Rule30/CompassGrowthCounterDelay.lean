import Rule30.CompassGrowthCounterWalkerSwitch

/-!
Ordinary reference launches with selectable initial slack. The
phase determines the geometric address independently of the
instruction selected at the contact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Delay
open Ruler (frame)
open Scale.Fresh (Ready single)

def power (u : Window) := u.width.log2/4
def ray (k : Nat) (u : Window) := (u.field k).ray

variable {k : Nat} (p : Program k) (c : State k)

structure Regular (u : Window) : Prop where
  holds : Holds p c u
  synced : Synced u
  canonical : ∃ w, u.width=2*date p w c

theorem regular (w : Nat) : Regular p c (reference p w c) := by
  have e := (measured_at p w c).1.trans (measured_at p w c).2
  refine ⟨placed_at p w c,?_,⟨w,e⟩⟩
  rw [Synced,e,physical,show 2*date p w c/2=date p w c by omega]
  exact ⟨by omega,rfl⟩

variable {p c} {u : Window}

theorem Regular.posted (h : Regular p c u) :
    Synced (post u) ∧ (post u).width=u.width+2 ∧
      accepts p (post u)=true ∧ relay p (post u)=Two.step p c := by
  have f := stays h.holds h.synced 0
  have y : Synced (post u) := f
  have e := h.holds.recovered (signal p u)
  rw [unchanged] at e
  exact ⟨y,e.1,aligned p _ y.1 y.2,h.holds.step.2.2.2.1⟩

theorem Regular.forward (h : Regular p c u) :
    (follow p u).width=2*date p (post u).width (Two.step p c) := by
  let v := post u
  obtain ⟨l,_,y,q⟩ := h.posted
  have a := (post_ready h.holds).after (jump p v)
  change Ready _ (-(v.width:Int)-2*↑(jump p v)) at a
  rw [show -(v.width:Int)-2*↑(jump p v)= -↑(v.width+2*jump p v:Nat) by omega] at a
  have e : (follow p u).width=(post u).width+2*jump p (post u) :=
    measured a (Nat.le_refl _)
  rw [e,jump,if_pos y,q]
  have := l.1
  have := Fast.after p (post u).width (Two.step p c)
  omega

theorem Regular.next (h : Regular p c u) :
    Regular p (Two.step p c) (follow p u) :=
  ⟨(advance h.holds).2,h.posted.1.later (post_ready h.holds) _,⟨_,h.forward⟩⟩

theorem Regular.always (h : Regular p c u) (n : Nat) :
    Regular p (source p c n) (state p u n) := by
  induction n generalizing u c with
  | zero => exact h
  | succ n ih => exact ih h.next

theorem Regular.result (h : Regular p c u) :
    Indexed k u ∧ level k (total c)<power u ∧
      2^(4*power u+1)≤u.width ∧ u.width<2^(4*power u+2) := by
  obtain ⟨w,e⟩ := h.canonical
  have f : u.width=(reference p w c).bound := e.trans (measured_at p w c).2.symm
  have z : power u=2*offset k w (total c)+level k (total c)+1 := by
    rw [power,f]
    exact (index p w c).1
  refine ⟨positioned p u w c f,by omega,?_⟩
  rw [e,z]
  exact span p w c

theorem Regular.phase (h : Regular p c u) :
    (post u).width.log2/4=power u ∧ 16≤(post u).width := by
  obtain ⟨_,_,l,r⟩ := h.result
  have e := h.posted.2.1
  have f : 16≤u.width := by
    have a := h.result.2.1
    unfold level at a
    exact Nat.le_trans (Nat.pow_le_pow_right (show 0<2 by decide)
      (show 4≤4*power u+1 by omega)) l
  have a : 2^(4*power u+1)≤(post u).width := by omega
  have b : (post u).width<2^(4*power u+3) := by
    rw [Nat.pow_succ _ (4*power u+2)]
    omega
  have g : (post u).width≠0 := by omega
  have := (Nat.le_log2 g).mpr a
  have := (Nat.log2_lt g).mpr b
  omega

theorem Regular.cut (h : Regular p c u) :
    ray k (follow p u)=Fast.cut p (post u) ∧ ray k (follow p u)<ray k u := by
  have e : ray k (follow p u)=Fast.cut p (post u) := by
    rw [ray,Window.field,h.forward,Fast.cut,h.posted.2.2.2,(measured_at p _ _).2]
  refine ⟨e,?_⟩
  rw [e]
  exact lower p h.result.1 (by rw [h.posted.2.1];omega)

theorem Regular.short (h : Regular p c u) : jump p (post u)<256*(post u).width := by
  obtain ⟨w,e⟩ := h.canonical
  obtain ⟨_,a,b,r⟩ := h.posted
  rw [jump,if_pos b,r,a,e]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ratio p c w)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Delay
