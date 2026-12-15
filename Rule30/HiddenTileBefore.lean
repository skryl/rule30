import Rule30.HiddenTileView

/-!
A fixed seven-cell alarm. The idle carrier never contains seven
successive ones. During the final gate the small table suffices up to
the penultimate tick. Seven ones on that tick would erase a required
interior bit at the meeting.
-/
namespace Rule30.HiddenTile.Station
open Ruler (frame)

def Alarm (x : Row) (t : Nat) := ∀ i : Int, -6≤i → i≤0 → run x t i=true

theorem gap : ∀ a b, ∀ t : Fin 17, ∀ i : Fin 26,
    ¬∀ k : Fin 7, window a b t.val (i.val+k.val)=true := by
  decide +kernel

theorem noGap (f : Int → Bool) (t : Nat) (i : Int) :
    ¬∀ k : Fin 7, braid f t (i+↑k.val)=true := by
  intro bad
  apply gap (f (i/26)) (f (i/26+1)) ⟨t%17,by omega⟩ ⟨(i%26).toNat,by omega⟩
  intro k
  have a := bad k
  change window _ _ (t%17) ((i%26).toNat+k.val)=true
  unfold braid lane at a
  unfold window
  rw [clock_mod,clock_mod]
  split
  · rw [show (i+↑k.val)/26=i/26 by omega,
      show ((i+↑k.val)%26).toNat=(i%26).toNat+k.val by omega] at a
    exact a
  · rw [show (i+↑k.val)/26=i/26+1 by omega,
      show ((i+↑k.val)%26).toNat=(i%26).toNat+k.val-26 by omega] at a
    exact a

theorem gateGap : ∀ b, ∀ t : Fin 22, ∀ p∈Gate.table b t.val,
    ¬∀ k : Fin 7, k.val≤23-t.val → p.testBit (23-t.val-k.val)=true := by
  decide +kernel

theorem Upper.before {x : Row} {n : Nat} {b : Bool} (h : Upper x n b)
    (ready : run x (moment n) (-3)=true)
    {t : Nat} (ht : t<moment n) : ¬Alarm x t := by
  intro bad
  by_cases a : t≤transit n+9
  · apply noGap (labels b) t (-6-↑t-lip n)
    intro k
    have g := bad (-6+↑k.val) (by omega) (by omega)
    rw [idleView h a _ (by omega) (by omega),
      show -6+↑k.val-↑t-lip n= -6-↑t-lip n+↑k.val by omega] at g
    exact g
  by_cases e : t+1=moment n
  · rw [←e,run,step,localRule,bad _ (by omega) (by omega),bad _ (by omega) (by omega),
      Bool.true_or] at ready
    exact Bool.false_ne_true ready
  let u := t-(transit n+9)
  have l : u<22 := by unfold u;unfold moment at *;omega
  obtain ⟨p,hp,w⟩ := Gate.each h.gate u (by omega)
  rw [←Ruler.add,show transit n+9+u=t by unfold u;omega] at w
  apply gateGap b ⟨u,l⟩ p hp
  intro k hk
  change k.val≤23-u at hk
  have g := w (23-u-k.val) (by unfold Gate.width;omega)
  rw [frame,show port n+↑(23-u-k.val)+↑t= -↑k.val by unfold port moment u;omega,
    bad _ (by omega) (by omega)] at g
  exact g.symm

end Rule30.HiddenTile.Station
