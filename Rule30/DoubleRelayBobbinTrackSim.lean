import Rule30.DoubleRelayBobbinTrackPick
import Rule30.DoubleRelayBobbinTrackZero
import Rule30.DoubleRelayBobbinTrackTypes

/-! A variable number of binary sweeps implements one command of a
finite-alphabet controller. Only nonempty controller words need a
representation. A halting word can leave any finite all-zero tail. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine Stops)
set_option Elab.async false

def Select (P w : Word) (h : Nat) :=
  (pick (2^(h+2)) (2^(h+1)) w).flatMap (emit P)

theorem selected (P w : Word) (h : Nat) (l : w.length%2^(h+2)=2^h) :
    (machine P).state (false,w) (h+2)=(false,Select P w h) := by
  have d : w.length=2^(h+2)*(w.length/2^(h+2))+2^(h+2)/4 := by
    rw [(quarters h).2.1,←l]
    exact (Nat.div_add_mod _ _).symm
  obtain ⟨u,a,_,b⟩ := schedule P w _ h _ rfl d
  have z : u=pick (2^(h+2)) (2^(h+1)) w := by
    apply List.ext_getElem?
    intro i
    rw [b,pick_at_of_pos (Nat.pow_pos (by decide)),(quarters h).2.2,Nat.pow_succ 2 h]
  rw [a,z]
  rfl

theorem select_iff (P w : Word) (h : Nat) (l : w.length%2^(h+2)=2^h) :
    Stops (machine P).compile (false,w) ↔ Stops (machine P).compile (false,Select P w h) := by
  rw [shifted (machine P) (false,w) (h+2),selected P w h l]

variable {α : Type}

theorem bridge (c : Controller α) (P : Word) (R : List α → Word → Prop)
    (pos : ∀w t,R w t → t≠[]) (active : ∀w t,R w t → w≠[])
    (sim : ∀w t,Ready c w → R w t → ∃h,t.length%2^(h+2)=2^h ∧
      (if kind c w = .halt then ∃n,Select P t h=List.replicate n false
       else R (step c w) (Select P t h)))
    {w : List α} {t : Word}
    (safe : ∀n,iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n))
    (rel : R w t) (hw : w≠[]) :
    Stops (machine P).compile (false,t) ↔ Halts (step c) (·=[]) w := by
  constructor
  · rw [Machine.terminal]
    rintro ⟨i,e⟩
    induction i using Nat.strongRecOn generalizing w t with
    | ind i ih =>
      obtain ⟨h,a,g⟩ := sim w t (safe 0 hw) rel
      by_cases z : kind c w=.halt
      · exact ⟨1,by rw [iterateSource,iterateSource,step,z]⟩
      rw [if_neg z] at g
      have b := selected P t h a
      have l : h+2<i := by
        apply Nat.lt_of_not_ge
        intro n
        exact prior _ _ (h+2) (by rw [b];exact pos _ _ g) _ n e
      have v := ih (i-(h+2)) (by omega) (w:=step c w) (t:=Select P t h)
        (fun n => safe (n+1)) g (active _ _ g)
        (by rw [←b,←Machine.advance,Nat.add_sub_of_le (by omega)];exact e)
      obtain ⟨j,f⟩ := v
      exact ⟨j+1,f⟩
  rintro ⟨i,e⟩
  induction i generalizing w t with
  | zero => exact False.elim (hw e)
  | succ i ih =>
    obtain ⟨h,a,g⟩ := sim w t (safe 0 hw) rel
    rw [select_iff P t h a]
    by_cases z : kind c w=.halt
    · rw [if_pos z] at g
      obtain ⟨n,f⟩ := g
      rw [f]
      exact zero _ _
    rw [if_neg z] at g
    exact ih (fun n => safe (n+1)) g (active _ _ g) e

end Rule30.DoubleRelay.Bobbin.Track
