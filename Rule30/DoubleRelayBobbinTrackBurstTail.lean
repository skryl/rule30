import Rule30.DoubleRelayBobbinTrackBurstWindow

/-! At halt the scale of every frame contributes a multiple of eight
to the projection. The final marker contributes one extra low. Thus
the next substitution turn has exactly 4k+1 consecutive low letters,
each invoking command four. The chosen input length gives a lower
bound on k, even if the simulated program halts immediately. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)
set_option Elab.async false

namespace Alphabet
variable {α : Type} (a : Alphabet α) (c : Controller α)

private theorem halt_width {b : Bool} {w : List α} {v : List (Sym α)}
    (p : Packed b w v) (g : ∀x∈w,c.kind x=.halt) :
    ∃k,(v.map (width c a.B)).sum=16*a.B*k+2*a.B+(if b then a.B/2 else 0) := by
  induction p with
  | done => exact ⟨1,by simp [width];omega⟩
  | guard _ ih =>
    obtain ⟨k,t⟩ := ih g
    exact ⟨k+1,by simp only [List.map_cons,List.sum_cons,width,t,Nat.mul_succ];omega⟩
  | junk _ ih =>
    obtain ⟨k,t⟩ := ih g
    exact ⟨k,by simp only [List.map_cons,List.sum_cons,width,t,Nat.zero_add]⟩
  | shadow _ ih =>
    obtain ⟨k,t⟩ := ih g
    exact ⟨k+1,by simp only [List.map_cons,List.sum_cons,width,t,Nat.mul_succ];omega⟩
  | @cell b x w v _ ih =>
    obtain ⟨k,t⟩ := ih (fun y e => g y (.tail _ e))
    exact ⟨k+1,by simp only [List.map_cons,List.sum_cons,width,t,Nat.mul_succ,g x (.head _)]
                  cases b <;> simp <;> omega⟩

private theorem ratio (B k : Nat) (h : 2≤B) :
    (16*B*k+2*B+B/2+2*B-1-B)/(2*B)=8*k+1 := by
  have d : 16*B*k=2*B*(8*k) := by
    rw [←Nat.mul_assoc,show 2*B*8=16*B by omega]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm,Nat.mul_succ,d]
    omega
  rw [Nat.mul_comm (8*k+1+1),Nat.mul_succ,Nat.mul_succ,d]
  omega

theorem halt_length {w : List α} {v : List (Sym α)}
    (p : Packed true w v) (g : ∀x∈w,c.kind x=.halt) :
    ∃k,v.length*a.capacity c≤k ∧ (a.scan c .stop v).length=8*k+1 := by
  obtain ⟨j,u⟩ := a.halt_width c p g
  have d : v.length*a.size c=16*a.B*(v.length*a.capacity c) := by
    rw [size,←Nat.mul_assoc,Nat.mul_comm v.length,Nat.mul_assoc]
  refine ⟨v.length*a.capacity c+j,Nat.le_add_right _ _,?_⟩
  rw [scan,pick_length,Lane.stride,Lane.offset,raw,tape_length,program_length,d,u,if_pos rfl,
    ←Nat.add_assoc,←Nat.add_assoc,←Nat.mul_add]
  exact ratio _ _ a.base

theorem burst_tail {w : List α} {v : List (Sym α)}
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀n,iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n))
    (p : Packed true w v) (g : Halts (step c) (·=[]) w) :
    ∃t k,v.length*a.capacity c≤k ∧
      iterateSource CTS.next (boundary (a.program c) (a.raw c v)) t=
        boundary (a.program c) (Z (8*k+1)) := by
  obtain ⟨n,e⟩ := g
  induction n generalizing w v with
  | zero => exact False.elim (p.active e)
  | succ n ih =>
    have hw : Ready c w := safe 0 p.active
    obtain ⟨y,f,h⟩ := trace c (a.extra c) ne hw p
    obtain ⟨j,m,o⟩ := entry_case a c w
    have q := a.end_offset c f
    rw [m,o] at q
    have l := Timing.reached (a.program c) (a.raw c v) j (a.program_pos c) (finish_mod q)
    change iterateSource CTS.next (boundary _ _) _=boundary _ _ at l
    have d : Select (a.program c) (a.raw c v) j =
        (a.scan c (entry c w) v).flatMap (emit (a.program c)) := by rw [Select,scan,m,o]
    rw [d] at l
    by_cases b : kind c w=.halt
    · have z : entry c w=.stop := by rw [entry,b]
      obtain ⟨k,hk,u⟩ := a.halt_length c p (fun x hx => (hw.2.1 x hx).trans b)
      rw [z] at l f
      obtain ⟨r,t⟩ := a.scan_stop c f rfl
      rw [t,Z_length] at u
      rw [t,u,zero_emit] at l
      exact ⟨_,k,hk,l⟩
    rw [a.scan_live c f ((entry_live c w).mpr b),restore] at l
    obtain ⟨t,k,hk,r⟩ := ih (fun i => safe (i+1)) (h b) e
    have u := (a.growth c f).1
    exact ⟨_+t,k,Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hk,by rw [Code.plus,l]; exact r⟩

end Alphabet

namespace Burst
variable {P : Word} {k : Nat} {x : CTS.Config (Shape.table P)} {t : Nat}

theorem from_tail (hP : 0<P.length)
    (e : iterateSource CTS.next x t=boundary P (Z (8*k+1))) :
    Burst x (t+20*(8*k+1)) (4*k+1) := by
  have d : iterateSource CTS.next x (t+20*(8*k+1))=
      Weave.start (machine P).compile (true,Z (4*k+1)) := by
    rw [Code.plus,e,boundary,Z,←Timing.zero_cost P false _ hP,Weave.step,Machine.exactly,
      halve,List.length_replicate,thin_zeros,show (8*k+1)%2=1 by omega,
      show (8*k+1+1)/2=4*k+1 by omega]
    rfl
  exact (send P _).shift d

end Burst

end Rule30.DoubleRelay.Bobbin.Track
