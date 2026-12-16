import Rule30.PentaChorus

/-! A sufficient horizon depends only on the fixed tables, an upper
bound on input length and the chosen command and retry bounds. -/
namespace Rule30.Penta.Chorus
open Rotor.Front.Pair.Compass
open Queue (launch skip limit data panel)
open Queue.Flare
open HiddenTile.Ivy.Fifo (Word line table)
open TrackOrigin (board)
open DoubleRelay.Bobbin.Track
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (n r : Nat) (e : Bool)

def width := (List.ofFn fun i : Fin p.size => (p.rules i).length).foldr Nat.max 0

theorem fits (n : Nat) : (table p n).length≤width p := by
  apply Queue.maxBound
  exact List.mem_ofFn.mpr ⟨HiddenTile.Ivy.Fifo.cursor p n,rfl⟩

theorem extent : (line p w n).length≤w.length+width p*n := by
  induction n with
  | zero => simp [line,HiddenTile.Ivy.Fifo.config,iterateSource,CTS.initial]
  | succ n ih =>
    have d := fits p n
    rw [HiddenTile.Ivy.Fifo.tick,Nat.mul_succ]
    cases h : line p w n with
    | nil => simp [HiddenTile.Ivy.Fifo.takeOne]
    | cons b v =>
      rw [h,List.length_cons] at ih
      cases b <;> simp [HiddenTile.Ivy.Fifo.takeOne] <;> omega

def scale (m : Nat) := 2^(m+1)*(panel c).P
def size (m : Nat) := 2^(3*n+3*(m+width p*n))

def horizon (m : Nat) :=
  scale c m*(size p n m+2^(3*n)*3+2^(3*n+3)*(r+12))+1

theorem startup (m : Nat) (h : w.length≤m) :
    start c p w n e≤size p n m+2^(3*n)*3 := by
  rw [start,(Observer.ready ..).1]
  apply Nat.add_le_add
  · apply Nat.le_trans (Queue.range ..).2
    have l := extent p w n
    exact Nat.pow_le_pow_right (by decide) (by unfold limit;omega)
  split
  · exact Retry.delay_le ..
  rw [skip,Nat.pow_succ]
  simp;omega

theorem room (m : Nat) (h : w.length≤m) :
    tick c p w n r e≤horizon c p n r m := by
  rw [tick,horizon]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul
  · rw [scale,TrackOrigin.scale]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.add_le_add (startup c p w n e m h) (Nat.mul_le_mul_left _ (chosen c p w n r e).2)

end Rule30.Penta.Chorus
