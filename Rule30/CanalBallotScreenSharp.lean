import Rule30.CanalBallotScreenPath

/-!
The four lengths needed to send the canonical pulse cannot be reduced.
The last aperture also separates a first local contact from a first
contact that carries the signal through the next station.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen

open Packet
variable {t k z u : Nat}
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 7000000

private theorem shorter (d : Int) (r : z%2^k=u%2^k) : Seen (lay d t z) d t k u := by
  refine ⟨lower _ _ _,?_⟩
  intro i l
  have p := congrArg (fun w => Nat.testBit w i) r
  dsimp only at p
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
    Bool.true_and] at p
  rw [upper,p]

theorem need85 (d : Int) : ∃ x, Seen x d 11 84 initial ∧ Off x d :=
  ⟨lay d 11 0x7825883f2e863e6e22f16,shorter _ (by decide),
    silent (k:=334) (by decide +kernel) d⟩

theorem need67 (d : Int) : ∃ x, Seen x d 74 66 first ∧ Off x d :=
  ⟨lay d 74 0x1e1ee713f683f2b4d,shorter _ (by decide),
    silent (k:=219) (by decide +kernel) d⟩

theorem need56 (d : Int) : ∃ x, Seen x d 97 55 second ∧ Off x d :=
  ⟨lay d 97 0xac8de7ede719c,shorter _ (by decide),
    silent (k:=230) (by decide +kernel) d⟩

theorem need43 (d : Int) : ∃ x, Seen x d 131 42 shared ∧ Off x d :=
  ⟨lay d 131 0x25fb415bdee6,shorter _ (by decide),
    silent (k:=188) (by decide +kernel) d⟩

def stoppedWord : Nat := 0x3d9fb415bdee6
def western : Nat := 0x7b3f682b7bdcd1c0f48423a

private theorem stoppedView (d : Int) :
    lay d 131 stoppedWord=lay (d-41) 132 western := by
  have base : ∀i : Fin 41,western.testBit i.val=ground 131 (40-i.val) := by
    decide +kernel
  have shift : western>>>41=stoppedWord := by decide
  funext i
  by_cases h : i≤d-41
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=d-41-↑j := ⟨(d-41-i).toNat,by omega⟩
    rw [(lower d 131 stoppedWord).west,lower]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=d-41+1+↑j := ⟨(i-d+40).toNat,by omega⟩
  rw [upper]
  by_cases l : j<41
  · rw [show d-41+1+↑j=d-↑(40-j:Nat) by omega,lower]
    exact (base ⟨j,l⟩).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [show d-41+1+↑(41+k:Nat)=d+1+↑k by omega,upper,←shift,Nat.testBit_shiftRight]

theorem need44 (d : Int) :
    ∃ x, Seen x d 131 43 shared ∧ First x d 101 ∧ Off x (d-41) := by
  have short : Seen (lay d 131 stoppedWord) d 131 43 shared := shorter _ (by decide)
  obtain ⟨h,g⟩ := localContact (y:=run (lay d 131 stoppedWord)) (s:=0) short (ordinary _ _ _ _)
  refine ⟨_,short,⟨g,?_⟩,?_⟩
  · intro i r
    simpa only [Nat.zero_add,Int.natCast_zero,Int.mul_zero,Int.sub_zero] using h i r 0
  rw [stoppedView]
  exact silent (k:=273) (by decide +kernel) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen
