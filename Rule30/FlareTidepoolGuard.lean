import Rule30.FlareEchoFilm

/-! A source may receive any finite sequence of diagnostic toggles
at sites 19 or farther east. Their dates need not be separated.
The six protected sites, the closed phase at 6 preceding an opening,
and the eleven-tick reset continue to hold. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open DoubleRelay.Bobbin.Track
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y z : Row} {a i j : Int} {t u n m k v : Nat}

structure Guard (x : Row) (u : Nat) (y : Row) : Prop where
  quiet : ∀n i, i<6 ∨ (i=6 ∧ Opens (u+n+1)) →
    run y n i=run (input x) (u+n) i
  poolAt : ∀n, (u+n)%11=0 → Pool (run y n)

theorem guard (x : Row) : Guard x 0 (input x) := by
  constructor
  · intro n i _;rw [Nat.zero_add]
  intro n h
  exact reset (pool x) _ (by omega)

theorem Guard.advance (h : Guard x u y) (m : Nat) : Guard x (u+m) (run y m) := by
  constructor
  · intro n i e
    rw [←run_add,Nat.add_assoc]
    exact h.quiet _ _ (by rwa [←Nat.add_assoc])
  intro n l
  rw [←run_add]
  exact h.poolAt _ (by rwa [←Nat.add_assoc])

theorem Guard.start (h : Guard x u y) (l : 19≤a) (e : (u+k)%11=0) (q : k≤11) :
    Pool (run (Quiet.Beam.veto y 0 a) k) := by
  have p := h.poolAt k e
  constructor
  · intro j v
    rw [clear _ _ _ (by omega),Nat.zero_add,p.1 j v]
  rw [←p.2]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases b : j<8
  · rw [Center.word_bit _ _ b,Center.word_bit _ _ b,clear _ _ _ (by omega),Nat.zero_add]
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt b)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d)]

theorem Guard.toggle (h : Guard x u y) (l : 19≤a) : Guard x u (Quiet.Beam.veto y 0 a) := by
  let k := 11-u%11
  have r : (u+k)%11=0 := by unfold k;omega
  have p := h.start l r (by unfold k;omega)
  constructor
  · intro n i e
    by_cases w : n≤k
    · rw [clear _ _ _ (by unfold k at *;omega),Nat.zero_add,h.quiet _ _ e]
    have s := reset (pool x) (u+k) r
    have a : run (Quiet.Beam.veto y 0 a) n=
        run (run (Quiet.Beam.veto y 0 a) k) (n-k) := by
      rw [←run_add,Nat.add_sub_of_le (by omega)]
    rw [a]
    rcases e with f|⟨rfl,f⟩
    · rw [protectedSites p s _ _ f,←run_add,show u+k+(n-k)=u+n by omega]
    rw [absent p (by unfold Opens at *;omega),absent (pool x) f]
  intro n e
  by_cases w : n≤k
  · exact h.start l e (by unfold k at *;omega)
  have g := reset p (n-k) (by omega)
  rwa [←run_add,Nat.add_sub_of_le (by omega)] at g

theorem Guard.switch (h : Guard x u y) (l : 19≤a) (b : Bool) :
    Guard x u (Echo.switch y 0 a b) := by
  cases b
  · exact h
  exact h.toggle l

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
