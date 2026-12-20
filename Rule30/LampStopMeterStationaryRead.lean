import Rule30.LampStopMeterStationary

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 10000000

/-!
The moving boundary can be cut arbitrarily far east. These two lemmas
transfer its first report to an actual two-sided orbit and prove eternal
silence when any fixed observation can be reproduced before an arbitrarily
distant release.
-/

namespace Field.Machine.Finite.Beacon
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x : Row} {i : Nat} {c : Bool}

theorem recognize (w : ∀j : Int,j≤20 → x j=wallpaper j)
    (h : ∀d : Nat,∃n : Nat,d≤n ∧ 2≤n ∧ Running (line x (n+20)) n i c) :
    First x (due 5 i c-7) c := by
  apply alarm
  · cases c <;> simp [due] <;> omega
  intro t l
  obtain ⟨n,m,a,z⟩ := h t
  have d : drop (line x (n+20)) n=Ripple.tail := by
    funext r
    rw [drop,line,w _ (by omega),wallpaper,
        show (-((↑(n+20:Nat):Int)-↑(n+r:Nat))%20).toNat=r%20 by omega]
    have g : ∀k : Fin 20,picture k 0=(Ripple.code true false).testBit k := by
      decide +kernel
    exact g ⟨r%20,by omega⟩
  have f := reached a ⟨z.pulses,truncate z.mark (short c),d⟩ 5 t (by decide) l
  rw [physical _ _ _ _ (by omega),
      show (↑(n+20:Nat):Int)+↑t-↑(n+4*5+t:Nat)=0 by omega] at f
  rw [f,answer,beat,beat,show (t+24*5)%30=(t+24*0)%30 by omega]

theorem silence (h : ∀u : Nat,∃y s c,(∀j : Int,j≤↑u → x j=y j) ∧ u<s ∧ First y s c)
    (u : Nat) (b : Bool) : ¬Signal x u b := by
  obtain ⟨y,s,c,e,l,g⟩ := h (u+7)
  have same (t : Nat) (j : Int) (a : j+↑t≤↑(u+7:Nat)) : Rule30.run x t j=Rule30.run y t j := by
    induction t generalizing j with
    | zero => exact e _ (by omega)
    | succ t ih =>
      rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
          ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  intro hit
  apply g.2 u (by omega) b
  intro r
  rw [←same _ _ (by omega)]
  exact hit r

end Field.Machine.Finite.Beacon
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
