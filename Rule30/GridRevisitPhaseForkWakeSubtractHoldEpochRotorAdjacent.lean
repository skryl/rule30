import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorPins

/-!
For every higher stage, a one-site diagnostic on the unedited orbit
cancels its next carry. Find the last tick when the second eastern
neighbor is low. Changing just the first eastern neighbor at that tick
changes the next update. All later updates through the requested date
mask that neighbor, so the destination still differs at readout.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Adjacent
open HiddenTile.Relay (put)
open Ruler (frame)
set_option maxHeartbeats 2000000

def Last (x : Row) (j : Int) (t n : Nat) :=
  t<n ∧ frame x t (j+2)=false ∧ ∀s,t<s → s<n → frame x s (j+2)=true

def flip (x : Row) (j : Int) (t : Nat) :=
  put (frame x t) (j+1) (!frame x t (j+1))

private theorem seek (x : Row) (j : Int) (n : Nat) :
    (∀t,t<n → frame x t (j+2)=true) ∨ ∃t,Last x j t n := by
  induction n with
  | zero => exact Or.inl (fun t h=>by omega)
  | succ n ih =>
    cases e : frame x n (j+2) with
    | false => exact Or.inr ⟨n,by omega,e,fun s h l=>by omega⟩
    | true =>
      rcases ih with a|⟨t,b,u,g⟩
      · exact Or.inl (fun s l=>if h : s=n then h.symm ▸ e else a s (by omega))
      exact Or.inr ⟨t,by omega,u,fun s h l=>if f : s=n then f.symm ▸ e else g s h (by omega)⟩

private theorem masked (x : Row) (j : Int) (n : Nat)
    (h : ∀t,t<2*n → frame x t (j+2)=true) : frame x (2*n) j=x j := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,HiddenTile.advance,localRule,h _ (by omega),
      HiddenTile.advance x (2*n) j,localRule,h _ (by omega),ih (fun t l=>h t (by omega))]
    simp

variable {x : Row} {j : Int} {t n : Nat}

theorem decides (h : frame x (2*n) j=(!x j)) : ∃t,Last x j t (2*n) := by
  rcases seek x j (2*n) with w|w
  · rw [masked x j n w] at h
    cases e : x j <;> simp [e] at h
  exact w

theorem preserved (x : Row) (j : Int) (t s : Nat) (i : Int) (l : j+1<i) :
    frame (flip x j t) s i=frame x (t+s) i := by
  rw [Ruler.add]
  apply Ruler.same (a:=j+2) _ _ i (by omega)
  intro p h
  rw [flip,put,if_neg (by omega)]

theorem Last.cancel (h : Last x j t n) (u : Nat) (l : t+u+1≤n) :
    frame (flip x j t) (u+1) j=(!frame x (t+(u+1)) j) := by
  induction u with
  | zero =>
    rw [HiddenTile.advance,Ruler.origin,show t+(0+1)=t+1 by omega,
      HiddenTile.advance,localRule,localRule,flip,put,if_neg (by omega),
      put,if_pos rfl,put,if_neg (by omega),h.2.1]
    exact (by decide : ∀a b : Bool,(a ^^ (!b || false))=(!(a ^^ (b || false)))) _ _
  | succ u ih =>
    rw [HiddenTile.advance,localRule,preserved _ _ _ _ (j+2) (by omega),
      ih (by omega),show t+(u+1+1)=t+(u+1)+1 by omega,
      HiddenTile.advance x (t+(u+1)) j,localRule,
      h.2.2 _ (by omega) (by omega)]
    simp

theorem Last.read (h : Last x j t n) :
    frame (flip x j t) (n-t) j=(!frame x n j) := by
  have a := h.1
  have b := h.cancel (n-t-1) (by omega)
  rwa [show n-t-1+1=n-t by omega,show t+(n-t)=n by omega] at b

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Adjacent

namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Tower
open Ruler (frame)
open Adjacent

theorem On.unit {x : Row} {j : Int} {k : Nat} {a : Tower} (h : a.On x j k)
    (m i : Nat) (l : m+2^(i+1)≤k) :
    let y := frame x (272*m)
    let q := a.site j (i+1)
    let n := 272*2^(i+1)
    q+1≤a.site j i ∧ frame y n q=(!y q) ∧
      ∃t,Last y q t n ∧ frame (Adjacent.flip y q t) (n-t) q=y q := by
  have z : frame (frame x (272*m)) (272*2^(i+1)) (a.site j (i+1))=
      (!frame x (272*m) (a.site j (i+1))) := by
    rw [←Ruler.add,←Nat.mul_add,h.bit m (i+1) l]
  refine ⟨by have := a.grows i;unfold site;omega,z,?_⟩
  have d := z
  rw [show 272*2^(i+1)=2*(136*2^(i+1)) by omega] at d
  obtain ⟨t,b⟩ := decides d
  rw [←show 272*2^(i+1)=2*(136*2^(i+1)) by omega] at b
  exact ⟨t,b,b.read.trans (by rw [z,Bool.not_not])⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Tower
