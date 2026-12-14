import Rule30.MotorLoopCausal

/-!
With a blank suffix the two-site comparison signals exactly for the
one input that writes one. Three negative cases are proofs for all time,
using the closed eastbound class. The finite numbers below give witnesses
for entering that class. The detector is always active.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop

def frameBits := List.ofFn fun i : Fin 62 => (frame 224).testBit i.val

theorem prepare (u : List Bool) :
    code.row (frameBits++u)=start 19 (Watched.pack u) := by
  rw [(encoded _).whole,start]
  apply congrArg (seed 19)
  have len : frameBits.length=62 := by simp [frameBits]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Watched.pack_bit]
  by_cases l : i<62
  · have e : frame 224%2^62=load (Watched.pack u)%2^62 := by unfold load;omega
    rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega),
      ←mod_bits e l]
    simp only [frameBits,List.getElem_ofFn,Option.getD_some]
  rw [List.getElem?_append_right (by omega),len,←Watched.pack_bit]
  exact (show i=62+(i-62) by omega) ▸ (by
    rw [show 62+(i-62)-62=i-62 by omega,load_high])

private def stays (w : Nat) : Nat → Bool
  | 0 => w%4==2
  | n+1 => !trigger w && stays (advance w) n

private theorem never {w n : Nat} (h : stays w n=true) : ¬Halts advance done w := by
  induction n generalizing w with
  | zero => exact escape (beq_iff_eq.mp h)
  | succ n ih =>
    simp only [stays,Bool.and_eq_true,Bool.not_eq_true'] at h
    rintro ⟨k,e⟩
    cases k with
    | zero =>
      change trigger w=true at e
      rw [h.1] at e
      contradiction
    | succ k => exact ih h.2 ⟨k,e⟩

private theorem silent {w n : Nat} {j : Int} (far : 19≤j) (h : stays w n=true) :
    ¬detects (seed j w) :=
  fun hit => never h ((correct (prepared j w) far).mpr hit)

theorem turn : trigger (word (load (args true false 0)) 15)=true := by decide +kernel

theorem alarm (a b : Bool) :
    detects (start 19 (args a b 0)) ↔ insert a b=true := by
  rw [start,←correct (prepared 19 _) (by decide)]
  cases a <;> cases b
  · exact iff_of_false (never (n:=26) (by decide +kernel)) (by decide)
  · exact iff_of_false (never (n:=19) (by decide +kernel)) (by decide)
  · exact iff_of_true ⟨15,turn⟩ (by decide)
  · exact iff_of_false (never (n:=23) (by decide +kernel)) (by decide)

theorem natural_report (a b : Bool) :
    let x := start 19 (args a b 0)
    detects x ↔ run x 22 113=true := by
  dsimp only
  rw [alarm,(autonomous a b 0).2.1]

/-- Starting just after a one-cell diagnostic. Flipping site 109 at
tick eleven suppresses the report, and so does an independent change
to site 113 at tick twenty-two. -/
theorem no_report_after_flip :
    ¬detects (flipAt true 109 (run (start 19 (args true false 0)) 11)) ∧
    ¬detects (flipAt true 113 (run (start 19 (args true false 0)) 22)) := by
  constructor
  · rw [phase,show (109:Int)=19+1+30+↑(59:Nat) by decide,flipped]
    exact silent (n:=16) (by decide) (by decide +kernel)
  rw [cycle _ (enabled_args _ _ _),show (113:Int)=19+2+92 by decide,changed_start,start]
  exact silent (n:=14) (by decide) (by decide +kernel)

end Rule30.Quick.Seven.Library.Steer.Motor.Loop
