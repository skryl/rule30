import Rule30.LampRelayResult

/-!
The eastern edge of a protected strip of the transmitter tile retreats
fifteen sites every 28 ticks. This leaves a substantial interval
after handoff during which the appended suffix cannot affect the
receiver. The argument uses only the unperturbed part of the tile.
-/
namespace Rule30.Quick.LampEcho

open Seven (base)
open Seven.Jump (time)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

def offset (n : Nat) := 938+15*n
def span (n : Nat) := 28*(76+n)
def start (n : Nat) := time n+25-(time n+29)%15

/-- Cumulative loss in each of the 28 phases. -/
def cut (d : Nat) := ((0xfeddddcba9887654443322211000:Nat) >>> (4*d))%16
def width (n t : Nat) := start n-15*(t/28)-cut (t%28)

private theorem small (d : Nat) : cut d≤15 := by
  unfold cut
  have h := Nat.mod_lt ((0xfeddddcba9887654443322211000:Nat) >>> (4*d)) (by decide : 0<16)
  omega

theorem begins (n : Nat) : width n 0≤time n+25 ∧ start n%15=11 := by
  unfold width start time
  omega

theorem wide {n t : Nat} (l : t≤span n) : offset n+t+1≤width n t := by
  have h := small (t%28)
  unfold span at l
  unfold width offset start time
  omega

theorem leftOver (n : Nat) :
    time n+21+13+965+13*n≤width n (span n)+span n ∧ span n≤time n := by
  rw [width,show span n%28=0 by unfold span;omega,show cut 0=0 by decide]
  unfold span start time
  omega

private theorem cycle : ∀ d : Fin 28,
    let k := 15*((d.val+1)/28)+cut ((d.val+1)%28)
    cut d.val≤k ∧ k≤cut d.val+1 ∧
      (k=cut d.val → base d.val (26-cut d.val:Int)=true) := by decide +kernel

theorem loss (n t : Nat) (l : t<span n) :
    width n (t+1)≤width n t ∧ width n t≤width n (t+1)+1 ∧
      (width n t=width n (t+1) → base t ↑(width n t)=true) := by
  have a := cycle ⟨t%28,by omega⟩
  dsimp only at a
  rw [show (t%28+1)%28=(t+1)%28 by omega] at a
  have s := (begins n).2
  have m := wide (n:=n) (t:=t+1) l
  have k := wide (n:=n) (t:=t) (by omega)
  unfold width at *
  refine ⟨by omega,by omega,?_⟩
  intro e
  have v := a.2.2 (by omega)
  rw [base,show t%28%7=t%7 by omega] at v
  rw [base,show (↑(start n-15*(t/28)-cut (t%28)):Int)%15=
    (26-cut (t%28):Int)%15 by omega]
  exact v

end Rule30.Quick.LampEcho
