import Rule30.PentaPostBeat
import Rule30.PentaCounterCost
import Rule30.PentaCM

/-! All sufficiently large controls force arbitrarily late period
failures at a fixed station, even away from any geometric calendar.
The bound may depend on the finite menu of panels and stations. -/
namespace Rule30.Penta.Post.Beat
set_option Elab.async false
open Rotor.Front.Pair.Compass.Queue (Panel)
open TrackHeartbeat (Carries)
open DoubleRelay.Bobbin.Universal (number program entry)
open Rhythm (control)

theorem tail (q : Panel) (i : Int) : ∃B,∀m>B,∀x,Loaded q x m → Noisy x i := by
  by_cases h : ∃n, 0<n ∧ ∃x,Loaded q x n ∧ Carries x i
  · obtain ⟨n,p,x,a,u⟩ := h
    exact ⟨n,fun _ l _ b => noise (fun v => distinct a b p l (only a b u v))⟩
  exact ⟨0,fun n p x a => noise (fun v => h ⟨n,p,x,a,v⟩)⟩

theorem menu (s : List (Panel × Int)) :
    ∃B,∀m>B,∀q i,(q,i)∈s → ∀x,Loaded q x m → Noisy x i := by
  induction s with
  | nil => exact ⟨0,fun _ _ _ _ e => by cases e⟩
  | cons qi s ih =>
    obtain ⟨q,i⟩ := qi
    obtain ⟨a,f⟩ := tail q i
    obtain ⟨b,g⟩ := ih
    refine ⟨max a b,?_⟩
    intro m l v j h
    rcases List.mem_cons.mp h with h|h
    · cases h
      exact f _ (by omega)
    exact g _ (by omega) _ _ h

theorem frames {α : Type} [DecidableEq α] (s : List α) (c : Controller α) (w : List α) :
    w.length ≤ (Penta.encode s c w).length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons a w ih =>
    simp only [Penta.encode,List.flatMap_cons,Penta.frame,List.length_append,List.length_cons,
      List.length_nil] at *
    omega

theorem long {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    s.x<(Five.input p s).length := by
  have a := frames (Counter.alphabet n) (Counter.controller p) (Counter.input s)
  rw [Counter.input_length] at a
  rw [Five.input,Binary.input,Tempo.encodeLen,Five.digits]
  have b := (Counter.width false s.x).2
  have c : s.x<2^s.x := Nat.lt_two_pow_self
  omega

def reed (y : Nat) := CM.input Two.CM.example3 (control y)

theorem runs (y : Nat) : y<(reed y).length := by
  let s := Two.CM.start Two.CM.example3 (control y)
  let p := Two.CM.program Two.CM.example3
  have a : y<number p s := Rhythm.register p s
  exact Nat.lt_trans a (long DoubleRelay.Bobbin.Universal.program ⟨entry,number p s,0⟩)

end Rule30.Penta.Post.Beat
