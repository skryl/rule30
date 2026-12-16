import Rule30.TrackChimeShortLoss

/-! A diagnostic edit at the first probe's first changed sample.
The edit cannot influence its partner before travelling the distance
between them. Precisely on a high it forces an earlier second loss. -/
namespace Rule30.TrackChime.Short
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open Pulse.Pair (invert flipped Prompt)
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem opposite (a b c d e f g : Bool)
    (z : alarm a b c d e f=false) (l : g≠f) : alarm a b c d e g=true := by
  decide +revert +kernel

def localEdit (x : Row) (t n : Nat) := invert x (t+n) (-1-↑n)
def altered (x : Row) (t n d : Nat) := resumed (localEdit x t n) (t+n) (d-n)

theorem earlierEq (x : Row) (t d n k : Nat) (v : n≤d) (a : k<n) :
    resume (localEdit x t n) (t+n) (d-n) k=view x (t+d) k := by
  have f := flipped x (t+n) (-1-↑n)
  rw [resume,localEdit,(f.after (d-n+k)).2 _ (by unfold station;omega),←run_add,view,
    show t+n+(d-n+k)=t+d+k by omega,show t+n+(d-n)=t+d by omega]

theorem arrivalNe (x : Row) (t d n : Nat) (v : n≤d) :
    resume (localEdit x t n) (t+n) (d-n) n≠view x (t+d) n := by
  have z := ((flipped x (t+n) (-1-↑n)).after (d-n+n)).1
  rw [resume,localEdit,view]
  rw [←run_add,show t+n+(d-n+n)=t+d+n by omega,
    show ↑(t+n:Nat)+(-1-↑n)+↑(d-n+n:Nat)=station (t+d) by unfold station;omega] at z
  rw [show t+n+(d-n)=t+d by omega]
  exact z

theorem earlierAlarm (x : Row) (t d n k : Nat) (v : n≤d) (a : k+5<n) :
    altered x t n d k=probe x (t+d) k := by
  rw [altered,resumed,probe,earlierEq _ _ _ _ _ v (by omega),
    earlierEq _ _ _ _ _ v (by omega),earlierEq _ _ _ _ _ v (by omega),
    earlierEq _ _ _ _ _ v (by omega),earlierEq _ _ _ _ _ v (by omega),
    earlierEq _ _ _ _ _ v (by omega)]

theorem force (x : Row) (t d n : Nat) (v : n≤d) (a : 5≤n)
    (z : probe x (t+d) (n-5)=false) : altered x t n d (n-5)=true := by
  rw [altered,resumed,Nat.sub_add_cancel a,earlierEq _ _ _ _ _ v (by omega),
    earlierEq _ _ _ _ _ v (by omega),earlierEq _ _ _ _ _ v (by omega),
    earlierEq _ _ _ _ _ v (by omega),earlierEq _ _ _ _ _ v (by omega)]
  rw [probe,Nat.sub_add_cancel a] at z
  exact opposite _ _ _ _ _ _ _ z (arrivalNe x t d n v)

theorem earliest (x : Row) (t d n k : Nat) (v : n≤d) (a : 5≤n)
    (z : Loss x (t+d) k) (e : n≠k) :
    Prompt (altered x t n d) (min n k-5) true := by
  obtain ⟨b,c⟩ := z
  constructor
  · intro u l
    rw [earlierAlarm x t d n u v (by omega)]
    exact c.1 _ (by omega)
  by_cases f : n<k
  · rw [Nat.min_eq_left (by omega)]
    exact force x t d n v a (c.1 _ (by omega))
  rw [Nat.min_eq_right (by omega),earlierAlarm x t d n _ v (by omega)]
  exact c.2

end Rule30.TrackChime.Short
