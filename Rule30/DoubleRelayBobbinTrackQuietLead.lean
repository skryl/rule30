import Rule30.DoubleRelayBobbinTrackQuietBeamRun

/-! One tick before each authenticated high, the same moving ray is
low. Every ray from its eastern neighbor to -2 is high. The complement
comes from the pair reference in the future, without a bit selected
from a replay of the tag program. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock pair)
set_option Elab.async false

theorem east {w : Word} {t k : Nat} (h : 2^(k+1) ∣ age 0 w+t)
    (i : Int) (u : clock.tap (k+1)<i) : run (board w) t (i+↑t)=pair i := by
  obtain ⟨r,e⟩ := h
  have d := clock.periodic 0 (k+1) r i u
  rw [Nat.zero_add,←e,clock.zero,clock.add,show clock.P=1 from rfl,Nat.one_mul] at d
  exact d

theorem rise {x : Row} {t : Nat} {i : Int}
    (h : run x t (i+1+↑t)=true ∨ run x t (i+2+↑t)=true) :
    run x (t+1) (i+↑(t+1:Nat))= !run x t (i+↑t) := by
  rw [run,Rule30.step,show i+↑(t+1:Nat)-1=i+↑t by omega,
    show i+↑(t+1:Nat)+1=i+2+↑t by omega,show i+↑(t+1:Nat)=i+1+↑t by omega]
  rcases h with h|h <;> simp [localRule,h]

theorem precursor {w : Word} {t k : Nat} (h : 2^(k+1) ∣ age 0 w+(t+1))
    (i : Int) (l : clock.tap (k+1)<i) (u : i≤ -2) : run (board w) t (i+↑t)=true := by
  have all (n : Nat) (hn : clock.tap (k+1)< -2-↑n) :
      run (board w) t (-2-↑n+↑t)=true := by
    induction n with
    | zero =>
      have e := clock.fixed (age 0 w+t) 0 (Int.le_refl 0)
      rw [clock.add,show clock.P=1 from rfl,Nat.one_mul] at e
      have z := rise (x:=board w) (t:=t) (i:= -2) (Or.inr (by rw [show (-2:Int)+2=0 by decide];exact e))
      rw [east h _ (by omega),show pair (-2)=false by decide] at z
      simpa using z.symm
    | succ n ih =>
      have z := rise (x:=board w) (t:=t) (i:= -2-↑(n+1:Nat))
        (Or.inl (by rw [show -2-↑(n+1:Nat)+1= -2-↑n by omega];exact ih (by omega)))
      rw [east h _ hn,show pair (-2-↑(n+1:Nat))=false by exact decide_eq_false (by omega)] at z
      simpa using z.symm
  simpa only [show -2-↑(-2-i).toNat=i by omega] using all (-2-i).toNat (by omega)

theorem inverted {w : Word} {t k : Nat} (h : 2^(k+1) ∣ age 0 w+(t+1)) :
    ray (board w) k t= !ray (board w) k (t+1) := by
  have := margin k
  have z := rise (x:=board w) (t:=t) (i:=clock.tap (k+1))
    (Or.inl (precursor h _ (by omega) (by omega)))
  rw [ray,ray,z,Bool.not_not]

def lead (p : CTS.Program) (w : Word) (loss : Nat → Nat) (k : Nat) :=
  tick p w.length (board w) loss k-1

theorem ahead (p : CTS.Program) (w : Word) (loss : Nat → Nat) (k : Nat) :
    lead p w loss k+1=tick p w.length (board w) loss k := by
  unfold lead tick late date
  have := Nat.two_pow_pos k
  omega

theorem before (p : CTS.Program) (w : Word) (loss : Nat → Nat) (k : Nat) :
    ray (board w) k (lead p w loss k)= !(line p w k).headD false := by
  have e := opening p w loss k
  rw [←ahead] at e
  rw [inverted e,ahead,←retry_bits p w loss k]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Quiet
