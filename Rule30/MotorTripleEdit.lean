import Rule30.MotorTriple

/-! Isolate the completed zero-controlled write. One diagnostic changes
exactly one cell at tick 45. At tick 66 both controllers are back.
At tick 88 only the edited copy returns. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Triple

private def z (u : Nat) := twoWords false true true u
private def alt (u : Nat) := z u ^^^ 0xf00

private theorem same (u : Nat) (i : Int) (hi : i<123 ∨ 126<i) :
    start 23 (alt u) i=start 23 (z u) i := by
  by_cases l : i<53
  · rw [start,start]
    by_cases left : i<23
    · rw [(prepared _ _).head.rail _ left,(prepared _ _).head.rail _ left]
    obtain ⟨r,rfl,hr⟩ : ∃ r : Nat, i=23+↑r ∧ r<30 :=
      ⟨(i-23).toNat,by omega,by omega⟩
    rw [←(prepared _ _).head.word _ hr,←(prepared _ _).head.word _ hr]
  by_cases p : i<115
  · obtain ⟨r,rfl,hr⟩ : ∃ r : Nat, i=23+30+↑r ∧ r<62 :=
      ⟨(i-53).toNat,by omega,by omega⟩
    rw [start,start,(prepared _ _).data,(prepared _ _).data]
    exact mod_bits (n:=62) (by unfold load;omega) hr
  obtain ⟨r,rfl⟩ : ∃ r : Nat, i=23+92+↑r := ⟨(i-115).toNat,by omega⟩
  have mask : (0xf00:Nat).testBit r=false := by
    by_cases h : r<8
    · have zero : (0xf00:Nat)%2^8=0%2^8 := by decide
      rw [mod_bits zero h];simp
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (show 0xf00<2^12 by decide)
       (Nat.pow_le_pow_right (by decide) (by omega))
  rw [literal,literal,alt,Nat.testBit_xor,mask,Bool.xor_false]

private def localAt (w k : Nat) :=
  localRule (w.testBit (6+k)) (w.testBit (7+k)) (w.testBit (8+k))

private theorem near (w k : Nat) :
    step (start 23 w) (122+↑k)=localAt w k := by
  rw [step,show (122:Int)+↑k-1=23+92+↑(6+k:Nat) by omega,
    show (122:Int)+↑k+1=23+92+↑(8+k:Nat) by omega,show (122:Int)+↑k=23+92+↑(7+k:Nat) by omega,
    literal,literal,literal]
  rfl

private theorem common {x y : Nat} (h : x%2^36=y%2^36) {k : Nat} (hk : k<6) :
    localAt x k=localAt y k := by
  rw [localAt,localAt,mod_bits h (show 6+k<36 by omega),
      mod_bits h (show 7+k<36 by omega),mod_bits h (show 8+k<36 by omega)]

private theorem agreement (u : Nat) : alt u%2^36=alt 0%2^36 := by
  rw [alt,alt,Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
  rw [z,z,two_low false true true u]

private theorem cell_test : ∀ i : Fin 6,
    localAt (alt 0) i.val=(localAt (z 0) i.val ^^ decide (i.val=5)) := by decide +kernel

/-- The auxiliary word differs in four sites one tick earlier. This equality
identifies its next row with an edit of exactly one output cell. -/
theorem one_change (u : Nat) :
    flipAt true 127 (run (launch false true true u) 45)=step (start 23 (alt u)) := by
  rw [show (45:Nat)=44+1 by decide,run,stage2]
  change flipAt true 127 (step (start 23 (z u)))=_
  funext i
  rw [flipAt,Bool.true_and]
  by_cases h : 122≤i ∧ i≤127
  · obtain ⟨k,rfl,hk⟩ : ∃ k : Nat, i=122+↑k ∧ k<6 :=
      ⟨(i-122).toNat,by omega,by omega⟩
    have lab : z u%2^36=z 0%2^36 := two_low _ _ _ _
    rw [near,near,common lab hk,common (agreement u) hk,
      cell_test ⟨k,hk⟩,show decide (122+↑k=(127:Int))=decide (k=5) by exact decide_eq_decide.mpr (by omega)]
  rw [decide_eq_false (by omega : ¬i=127),Bool.xor_false,step,step,
    same u (i-1) (by omega),same u i (by omega),same u (i+1) (by omega)]

private theorem changed3 (u : Nat) : enabled (alt u)=true := by
  rw [enabled_low (low 12 (by decide) (agreement u))]
  decide +kernel

private theorem changed4 (u : Nat) : enabled (payload (alt u))=true := by
  rw [enabled_low (truncate (n:=12) (agreement u))]
  decide +kernel

def diagnostic (u : Nat) := flipAt true 127 (run (launch false true true u) 45)

/-- The ordinary and diagnostic rows are in exactly the same format at
absolute tick 66. The diagnostic clock begins right after tick 45. -/
theorem both (u : Nat) :
    (∃ r, run (launch false true true u) 66=start 25 r) ∧
    (∃ s, run (diagnostic u) 21=start 25 s) := by
  refine ⟨⟨_,stage3 _ _ _ _⟩,⟨payload (alt u),?_⟩⟩
  rw [diagnostic,one_change]
  have h := cycle 23 (changed3 u)
  rw [show (22:Nat)=1+21 by decide,run_add] at h
  exact h

theorem different (u : Nat) :
    (¬∃ r, run (launch false true true u) 88=start 27 r) ∧
    (∃ s, run (diagnostic u) 43=start 27 s) := by
  constructor
  · rw [stage4];decide
  refine ⟨payload (payload (alt u)),?_⟩
  rw [diagnostic,one_change]
  have h := cycle 23 (changed3 u)
  rw [show (22:Nat)=1+21 by decide,run_add] at h
  rw [show (43:Nat)=21+22 by decide,run_add]
  have e : run (step (start 23 (alt u))) 21=start 25 (payload (alt u)) := h
  rw [e]
  exact cycle 25 (changed4 u)

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Triple
