import Rule30.DoubleRelayBobbinTrackGrowth
import Rule30.DoubleRelayBobbinTrackTiming

/-! Tape growth occurs on the actual trajectory of the ordinary eight
appendants. If the first controller step is local, the padding produced
by that step amplifies on every subsequent live pass. -/
namespace Rule30.DoubleRelay.Bobbin.Track
set_option Elab.async false

theorem iter_next {X : Type} (f : X → X) (x : X) (k : Nat) :
    iterateSource f x (k+1)=f (iterateSource f x k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

namespace Alphabet
variable {α : Type} (a : Alphabet α) (c : Controller α)

def loaded (v : List (Sym α)) :=
  CTS.initial (Shape.table (a.program c)) (Weave.input (a.raw c v))

def first (w : List α) :=
  CTS.initial (Shape.table (a.program c)) (Weave.input (a.input c w))

theorem move {w : List α} {v t : List (Sym α)}
    (r : Trace c (a.extra c) (entry c w) v t) (e : kind c w≠.halt) :
    ∃ d,iterateSource CTS.next (a.loaded c v) d=a.loaded c t := by
  obtain ⟨k,m,z⟩ := entry_case a c w
  have q := a.end_offset c r
  rw [m,z] at q
  have h : Select (a.program c) (a.raw c v) k=a.raw c t := by
    have f := a.scan_live c r ((entry_live c w).mpr e)
    rw [scan,m,z] at f
    rw [Select,f,raw,restore]
  have p : 0<(a.program c).length := by rw [a.program_length c];exact a.size_pos c
  have y := Timing.reached _ _ k p (finish_mod q)
  rw [h] at y
  exact ⟨_,y⟩

variable {w : List α} (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀n,iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n))

include ne safe in
theorem expansion (k : Nat) (active : iterateSource (step c) w k≠[]) :
    ∃ t v,iterateSource CTS.next (a.first c w) t=a.loaded c v ∧
      Packed true (iterateSource (step c) w k) v ∧
      (w.length+1)*2^k≤v.length ∧
      (kind c w=.localStep → 0<k → (w.length+1)*a.capacity c^k≤padding v) := by
  induction k with
  | zero =>
    refine ⟨0,_,rfl,initial active,?_,fun _ e => False.elim (Nat.lt_irrefl _ e)⟩
    rw [Nat.pow_zero,Nat.mul_one]
    cases w <;> simp [mark]
  | succ k ih =>
    rw [iter_next] at active ⊢
    have live : kind c (iterateSource (step c) w k)≠.halt := by
      intro h
      exact active (by rw [step,h])
    have u : iterateSource (step c) w k≠[] := by
      intro h
      exact live (by rw [h];rfl)
    obtain ⟨t,v,run,p,g,h⟩ := ih u
    obtain ⟨v',r,p'⟩ := trace c (a.extra c) ne (safe k u) p
    obtain ⟨d,d'⟩ := a.move c r live
    obtain ⟨length,pad,all⟩ := a.growth c r
    refine ⟨t+d,v',?_,p' live,?_,?_⟩
    · rw [Code.plus,run,d']
    · rw [Nat.pow_succ,←Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ g) length
    intro start _
    rw [Nat.pow_succ,←Nat.mul_assoc]
    cases k with
    | zero =>
      have q : (entry c (iterateSource (step c) w 0)).stride a.B=8*a.B := by
        rw [iterateSource,entry,start];rfl
      exact Nat.le_trans (Nat.mul_le_mul_right _ g) (all q)
    | succ k =>
      exact Nat.le_trans (Nat.mul_le_mul_right _ (h start (Nat.succ_pos _))) pad

end Alphabet
end Rule30.DoubleRelay.Bobbin.Track
