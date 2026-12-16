import Rule30.DoubleRelayBobbinTrackQuietLeakPort
import Rule30.DoubleRelayBobbinTrackQuietLeakSpare

/-! Beyond the original width, an authenticated appointment
determines the whole remaining tape numeral if the accumulated
miss count is known. Without that count the head bit remains fixed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def decoder (k t misses : Nat) := (t+2)/2^(k+1)-1-2*misses

theorem current (p : CTS.Program) (w : Word) (r : Nat → Nat) {k : Nat}
    (g : w.length≤k) :
    decoder k (Relay.date p w r k) (delay r k)=number (line p w k) := by
  have l := Nat.lt_of_lt_of_le (Anchor.Station.bound w) (Nat.pow_le_pow_right (by decide) g)
  have h := (parts p w r k).1
  rw [Nat.div_eq_of_lt l] at h
  unfold decoder
  omega

theorem entire {p q : CTS.Program} {u v : Word} {r s : Nat → Nat} {k : Nat}
    (a : u.length≤k) (b : v.length≤k) (w : (line p u k).length=(line q v k).length)
    (m : delay r k=delay s k) (h : Relay.date p u r k=Relay.date q v s k) :
    line p u k=line q v k := by
  apply Anchor.Station.injective w
  rw [←current p u r a,←current q v s b,h,m]

theorem no_retries (p : CTS.Program) (w : Word) {k : Nat} (g : w.length≤k) :
    decoder k (Relay.date p w (fun _ => 0) k) 0=number (line p w k) := by
  have a (j : Nat) : delay (fun _ => 0) j=0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [delay,ih]
  have e := current p w (fun _ => 0) g
  rwa [a] at e

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak
