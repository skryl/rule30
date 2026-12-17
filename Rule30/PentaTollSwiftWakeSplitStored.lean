import Rule30.PentaTollSwiftWakeSplitAdder

/-!
The lower result bit really is the doubling column for delay four.
Whenever two arithmetic results differ, every digit at level three
or higher receives repeated distinct writes from the two runs.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
open Clock Carrier CounterSpread
set_option Elab.async false
set_option maxHeartbeats 1700000

variable {w v : List Inputs} {a b c d : Bool}

theorem toggleFour (a b c : Bool) :
    iterate (finalWord a b c) 4 % 2^30=finalWord a b c ^^^ 2^29 := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem afterFour (w : List Inputs) (a b : Bool) :
    Returns (row w a b) 28 36 4 ∧
      ray (row w a b) (36+4) 29≠ray (row w a b) 36 29 := by
  have h := settled w a b
  have u := truncate (follows ((rooted w a b).after 36) h 4)
  rw [toggleFour,←Carrier.add] at u
  constructor
  · intro i l
    by_cases v : i<0
    · rw [((rooted w a b).after _).blank i v,((rooted w a b).after _).blank i v]
    have g := u i.toNat (by omega)
    rw [Nat.testBit_xor,h _ (by omega),Nat.testBit_two_pow,
      Int.toNat_of_nonneg (by omega)] at g
    simpa [show 29≠i.toNat by omega,show i.toNat≠29 by omega] using g.symm
  have g := u 29 (by decide)
  rw [Nat.testBit_xor,h _ (by decide),Nat.testBit_two_pow] at g
  change (ray _ _ 29 ^^ true)=ray _ _ 29 at g
  exact (show ∀ p q : Bool,(p ^^ true)=q → q≠p by decide) _ _ g

theorem sumTap (w : List Inputs) (a b : Bool) : Tap (row w a b) 4 29 := by
  obtain ⟨j,u⟩ := (rooted w a b).clocks (p:=4) (by decide)
  obtain ⟨l,g⟩ := afterFour w a b
  have e : j=29 := u.found (by decide) l (by
    rw [show 36+4+4=36+8 by decide,(recurring w a b) (↑(29:Nat)) (by decide)]
    exact Ne.symm g)
  rwa [e] at u

theorem sameCarry (e : (a && b)=(c && d)) (w v : List Inputs) :
    Agree 28 (ray (row w a b) 36) (ray (row v c d) 36) := by
  intro i l
  by_cases n : i<0
  · rw [((rooted w a b).after _).blank i n,((rooted v c d).after _).blank i n]
  have r : ∀ a b c d p q : Bool,(a && b)=(c && d) →
      finalWord a b p % 2^29=finalWord c d q % 2^29 := by decide +kernel
  have g := congrArg (fun z : Nat => z.testBit i.toNat)
    (r a b c d (mode w) (mode v) e)
  dsimp only [mode] at g
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    settled w _ _ _ (by omega),settled v _ _ _ (by omega),
    Int.toNat_of_nonneg (by omega)] at g
  simpa [show i.toNat<29 by omega] using g

theorem differentSum (e : (a && b)=(c && d))
    (f : lower a b (mode w)≠lower c d (mode v)) :
    Opposite (row w a b) (row v c d) 29 116 := by
  intro t l
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  induction m with
  | zero =>
    have j := (readout (again w a b 10)).2.2.2
    have k := (readout (again v c d 10)).2.2.2
    change ray _ (testTime 10) 29≠ray _ (testTime 10) 29
    rwa [j,k]
  | succ m ih =>
    have q := (sameCarry e w v).after (80+m)
    rw [←Carrier.add,←Carrier.add,show 36+(80+m)=116+m by omega] at q
    have h := (sumTap w a b).guard (t:=116+m) (by omega)
    change ray _ _ 28=false at h
    rw [←Nat.add_assoc,advance,advance,show (29:Int)-2=27 by decide,
      show (29:Int)-1=28 by decide,←q _ (by decide),←q 28 (by decide),h]
    simpa [localRule] using ih (by omega)

def Higher (x y : Row) (p : Nat) :=
  ∃ j k,Tap x p j ∧ Tap y p k ∧
    Recurs x y p j k (max 116 (max ((j-1)*p) ((k-1)*p)))

theorem separated (f : ((a && b),lower a b (mode w))≠((c && d),lower c d (mode v)))
    (n : Nat) : Higher (row w a b) (row v c d) (2^(n+3)) := by
  have p := Nat.two_pow_pos (n+3)
  obtain ⟨j,h⟩ := (rooted w a b).clocks p
  obtain ⟨k,g⟩ := (rooted v c d).clocks p
  have l := (sumTap w a b).before h (show 4+4 ∣ 2^(n+3) by
    exact ⟨2^n,by rw [Nat.pow_add,Nat.mul_comm]⟩)
  refine ⟨j,k,h,g,?_⟩
  by_cases e : (a && b)=(c && d)
  · have r : lower a b (mode w)≠lower c d (mode v) := fun a => f (by rw [e,a])
    exact actual (rooted w _ _) (rooted v _ _) h g p (differentSum e r) (by omega)
  have z : Opposite (row w a b) (row v c d) 3 116 :=
    fun t u => distinct e w v t (by omega)
  exact actual (rooted w _ _) (rooted v _ _) h g p z (by omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
