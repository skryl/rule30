import Rule30.FlareTidepoolRead

/-! A sufficiently remote intervention preserves the Tidepool
boundary after restarting at the next complete clock period. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n m k r d : Nat}

theorem reset (z : Pool x) (r : Nat) (h : r%11=0) : Pool (run x r) := by
  have g := follow z r
  rw [h] at g
  have e : ∀v : Fin 2048,(mask 0).testBit v.val=true → v.val%256=26 := by
    decide +kernel
  refine ⟨g.1,?_⟩
  have p := e ⟨_,short (run x r) 0 11⟩ g.2
  dsimp only at p
  have c : wrd (run x r) 0 11%1024=wrd (run x r) 0 10 := crop ..
  have b : wrd (run x r) 0 10%512=wrd (run x r) 0 9 := crop ..
  have l : wrd (run x r) 0 9%256=wrd (run x r) 0 8 := crop ..
  omega

theorem clear (x : Row) (u k : Nat) (d : j+↑k<a) :
    run (Quiet.Beam.veto x u a) k j=run x (u+k) j := by
  rw [run_add]
  apply light_cone
  intro p b c
  rw [Quiet.Beam.veto,if_neg (by omega)]

theorem resetAfter (z : Pool x) (h : (u+k)%11=0) (l : 8+↑k≤a) :
    Pool (run (Quiet.Beam.veto x u a) k) := by
  have g := reset z (u+k) h
  constructor
  · intro j v
    rw [clear _ _ _ (by omega),g.1 j v]
  rw [←g.2]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases b : j<8
  · rw [word_bit _ _ b,word_bit _ _ b,clear _ _ _ (by omega)]
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt b)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d)]

/-- The restart may skip any whole number of eleven-tick clock periods. -/
structure Recovery (t u k : Nat) (a : Int) : Prop where
  slot : Opens t
  aligned : (u+k)%11=0
  early : u+k≤t
  remote : 8+↑k≤a

theorem Recovery.slotAfter (g : Recovery t u k a) : Opens (t-(u+k)) := by
  have v := g.slot
  have e := g.aligned
  have l := g.early
  unfold Opens at *
  omega

theorem Recovery.fits (g : Recovery t u k a) :
    Pin.Fits (t-(u+k)) (Pin.place t) := by
  have e := g.aligned
  have l := g.early
  have h := Pin.ready t
  unfold Pin.Fits at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
