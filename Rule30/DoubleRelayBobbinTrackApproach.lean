import Rule30.DoubleRelayBobbinTrackFixed
import Rule30.DoubleRelayBobbinTrackTimingLast

/-! Every halting computation produced by the controller compiler
takes the same terminal path through a nonempty all-low tail. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def boundary (P w : Word) := Weave.start (machine P).compile (false,w)

def Drain (P w : Word) : Prop :=
  ∃t n, 0<n ∧ iterateSource CTS.next (boundary P w) t=boundary P (Z n)

def closing (P : Word) := Weave.start (machine P).compile (true,[false])
def pulse (P : Word) : CTS.Config (Shape.table P) :=
  ⟨⟨6,by change 6<8;decide⟩,true::Z 9⟩

namespace Alphabet
variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem program_pos : 0<(a.program c).length := by
  rw [program_length]
  exact a.size_pos c

theorem raw_width {w : List α} {v : List (Sym α)} (p : Packed true w v) :
    16*a.B≤(a.raw c v).length := by
  have e : v≠[] := by cases p <;> simp
  obtain ⟨s,r,rfl⟩ := List.exists_cons_of_ne_nil e
  rw [raw,tape_cons,List.length_append,block_length,program_length,size]
  have h := Nat.mul_le_mul_left (16*a.B) (a.capacity_pos c)
  rw [Nat.mul_one] at h
  omega

theorem drain_step (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    {w : List α} {u : Word} (hw : Ready c w) (h : kind c w=.halt)
    (r : a.Represents c w u) : Drain (a.program c) u := by
  obtain ⟨v,p,rfl⟩ := r
  obtain ⟨t,f,_⟩ := trace c (a.extra c) ne hw p
  have l : entry c w=.stop := by rw [entry,h]
  rw [l] at f
  obtain ⟨n,q⟩ := a.scan_stop c f rfl
  have b := a.end_offset c f
  obtain ⟨k,m,z⟩ := entry_case a c w
  rw [l] at m z
  rw [m,z] at b
  have step := Timing.reached (a.program c) (a.raw c v) k (a.program_pos c) (finish_mod b)
  have out : Select (a.program c) (a.raw c v) k = Z n := by
    unfold scan at q
    rw [m,z] at q
    rw [Select,q,zero_emit]
  rw [out] at step
  refine ⟨_,n,?_,step⟩
  have d := congrArg List.length q
  rw [scan,pick_length,Z_length,Lane.stride,Lane.offset] at d
  have g := a.base
  have u := a.raw_width c p
  rw [←d]
  exact Nat.div_pos (by omega) (by omega)

theorem drain (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    {w : List α} {u : Word} (r : a.Represents c w u)
    (safe : ∀n,iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n))
    (halts : Halts (step c) (·=[]) w) : Drain (a.program c) u := by
  obtain ⟨k,e⟩ := halts
  induction k generalizing w u with
  | zero => exact False.elim (a.active c r e)
  | succ k ih =>
    have hw : Ready c w := safe 0 (a.active c r)
    by_cases g : kind c w=.halt
    · exact a.drain_step c ne hw g r
    obtain ⟨j,h,d⟩ := a.simulate c ne hw r
    rw [if_neg g] at d
    obtain ⟨t,n,v,f⟩ := ih d (fun i => safe (i+1)) e
    refine ⟨Timing.commands (a.program c) u j+t,n,v,?_⟩
    rw [boundary,Code.plus,Timing.reached _ _ _ (a.program_pos c) h]
    exact f

end Alphabet

namespace Drain
variable {P w : Word} (r : Drain P w) (g : 0<P.length)
include r g

theorem last20 : ∃t,iterateSource CTS.next (boundary P w) t=closing P := by
  obtain ⟨t,n,hn,d⟩ := r
  refine ⟨t+(40*n-20),?_⟩
  rw [Code.plus,d]
  exact Timing.last20 P g n hn

theorem last10 : ∃t,iterateSource CTS.next (boundary P w) t=pulse P := by
  obtain ⟨t,d⟩ := r.last20 g
  refine ⟨t+10,?_⟩
  rw [Code.plus,d]
  exact Timing.singleton10 P

end Drain
end Rule30.DoubleRelay.Bobbin.Track
