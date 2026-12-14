import Rule30.CompassProgram

/-!
A shorter common detector works regardless of the neighboring
commands. The region before an output is checked against itself,
and against 160 stock cells on the next pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Ruler

def signature := phaseWord >>> 671
def bandWord : Nat := 0x7573538d9e2cba19bc297ad2a3ab9a9c6cf165d0

def Mark (x : Row) := Fits x (-1681) 1977 signature
def Band (x : Row) := Fits x (-655) 160 bandWord
def detector := Wake.detector (-1681) 1977 signature

theorem fires {x : Row} : detector.fires x ↔ Mark x ∧ x 296=true :=
  detector_eq _ _ _

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

variable {o : Command} {u : Motion.Tape} {x : Row} {t : Nat}

theorem Active.mark (h : Active o (contact false u) x) : Mark (run x 953) := by
  intro i hi
  have v := phaseClean (671+i) (by omega)
  have e : Live clean := prepared _
  rw [show (-2352:Int)+↑(671+i:Nat)=295-↑(1976-i:Nat) by omega,e.first] at v
  rw [show (-1681:Int)+i=295-↑(1976-i:Nat) by omega,h.left,signature,Nat.testBit_shiftRight]
  exact (stable u wire _ (by omega)).trans v

theorem band (h : ∀ j : Int, -655≤j → j< -495 → x j=stock 0 j) : Band x := by
  have e : ∀ i : Fin 160, stock 0 (-655+i.val)=bandWord.testBit i.val := by decide +kernel
  intro i hi
  exact (h _ (by omega) (by omega)).trans (e ⟨i,hi⟩)

theorem Active.band (h : Active o u x) : Band x := by
  apply Write.band
  intro j lo hi
  have v := h.2 (-1-j).toNat
  rw [show (-1:Int)-↑(-1-j).toNat=j by omega,Command.tile,if_pos (by omega),
    Command.header,if_pos (by omega),show (-1:Int)-↑(-1-j).toNat=j by omega] at v
  exact v

private def testGap (v d : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (!decide (LowEq v (signature >>> d) (1977-2*d))) && testGap (E v) (d+1) n

private def testNext (v d : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (!decide (LowEq (v >>> (1026-d)) bandWord 160)) && testNext (E v) (d+1) n

private theorem gapCert : testGap (E signature) 1 978=true := by decide +kernel
private theorem nextCert : testNext signature 0 706=true := by decide +kernel

private theorem gapMiss {d n : Nat} (h : testGap (evolve signature d) d n=true)
    (lo : d≤t) (hi : t<d+n) :
    ¬LowEq (evolve signature t) (signature >>> t) (1977-2*t) := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [testGap,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
    by_cases e : d=t
    · subst t;exact h.1
    refine ih (d:=d+1) ?_ (by omega) (by omega)
    rw [evolve_add]
    exact h.2

private theorem nextMiss {d n : Nat} (h : testNext (evolve signature d) d n=true)
    (lo : d≤t) (hi : t<d+n) :
    ¬LowEq (evolve signature t >>> (1026-t)) bandWord 160 := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [testNext,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
    by_cases e : d=t
    · subst t;exact h.1
    refine ih (d:=d+1) ?_ (by omega) (by omega)
    rw [evolve_add]
    exact h.2

theorem sameCone {j : Int} {i n v : Nat}
    (h : Fits x j n v) (e : 2*t+i<n) :
    frame x t (j+i)=(evolve v t).testBit i := by
  induction t generalizing i with
  | zero => rw [origin,evolve,h _ (by omega)]
  | succ t ih =>
    rw [add,tick,evolve_add,show evolve (evolve v t) 1=E (evolve v t) by rfl,E_bit,
      show j+i+1=j+↑(i+1:Nat) by omega,show j+i+2=j+↑(i+2:Nat) by omega,
      ih (by omega),ih (by omega),ih (by omega)]

theorem low {a b k : Nat} (h : ∀ i<k, a.testBit i=b.testBit i) : LowEq a b k := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold mask
  rw [Nat.testBit_and,Nat.testBit_and,show ((1:Nat) <<< k)-1=Rule30.Plan.Packed.ones k by rfl,
      Rule30.Plan.Packed.ones_bit]
  by_cases e : i<k
  · rw [h i e]
  rw [decide_eq_false e,Bool.and_false,Bool.and_false]

theorem Mark.noRepeat (h : Mark x) (lo : 0<t) (hi : t≤978) : ¬Mark (run x t) := by
  intro p
  apply gapMiss (d:=1) (n:=978) (t:=t) gapCert lo (by omega)
  apply low
  intro i e
  rw [← sameCone (t:=t) (i:=i) h (by omega),frame,
      show (-1681:Int)+i+t= -1681+↑(t+i:Nat) by omega,p _ (by omega),Nat.testBit_shiftRight]

theorem Mark.noBand (h : Mark x) (hi : t≤705) : ¬Band (run x t) := by
  intro p
  apply nextMiss (d:=0) (n:=706) (t:=t) nextCert (by omega) (by omega)
  apply low
  intro i e
  rw [Nat.testBit_shiftRight,← sameCone (t:=t) (i:=1026-t+i) h (by omega),frame,
      show (-1681:Int)+↑(1026-t+i:Nat)+t= -655+i by omega,p _ e]

theorem timing (h : Mark (run x 953)) (b : Band (run x 2634)) (lt : t<2634) :
    Mark (run x t) ↔ t=953 := by
  constructor
  · intro p
    by_cases early : t<953
    · apply (p.noRepeat (t:=953-t) (by omega) (by omega)).elim
      rw [← run_add,show t+(953-t)=953 by omega]
      exact h
    by_cases late : 953<t
    · by_cases close : t≤953+978
      · apply (h.noRepeat (t:=t-953) (by omega) (by omega)).elim
        rw [← run_add,show 953+(t-953)=t by omega]
        exact p
      apply (p.noBand (t:=2634-t) (by omega)).elim
      rw [← run_add,show t+(2634-t)=2634 by omega]
      exact b
    omega
  rintro rfl
  exact h

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
