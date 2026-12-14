import Rule30.CompassToggle
import Rule30.CompassWriteEnd
import Rule30.CompassPrefixes

/-!
Two computations at one stationary gate. The first reads two earlier
writes. The second reads that result and a subsequently written bit.
Both computations have the same fixed periodic tails for all inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write.Chain
set_option maxRecDepth 40000
set_option maxHeartbeats 100000000
set_option Elab.async false

/-- An exact evaluator, sharing the first 953 updates of a pass. -/
def pass (o : Command) (s : Nat) : Nat :=
  let y := Prefix.steps (prepend s) 953
  let h := y.testBit 1977
  let z := if h = o.result h then y else y ^^^ (1 <<< 1977)
  Prefix.steps (z ^^^ (o.replace.toNat <<< 1978)) 1681

theorem pass_eq (o : Command) (s : Nat) : pass o s = o.next s := by
  unfold pass
  simp only [Prefix.steps_eq]
  rfl

def sensed (s : Nat) := (Prefix.steps (prepend s) 953).testBit 1977

theorem sensed_eq (s : Nat) : sensed s = bitAt s := by
  rw [sensed,Prefix.steps_eq,bitAt]

def choose (r : Bool) : Command := ⟨false,r⟩

def program (a b r c d : Bool) : Program
  | 0 => set a
  | 1 => set b
  | 2 => choose r
  | 3 => set c
  | 4 => choose d
  | 5 => sample
  | _ => invert

def evaluate (w : Nat) (a b r c : Bool) : Bool × Bool :=
  let z := pass (set b) (pass (set a) (startWord w))
  ((choose r).result (sensed z), sensed (pass (set c) (pass (choose r) z)))

theorem evaluate_eq (w : Nat) (a b r c : Bool) :
    evaluate w a b r c =
      (answer (program a b r c false) (startWord w) 2,
       answer (program a b r c false) (startWord w) 4) := by
  simp only [evaluate,pass_eq,sensed_eq]
  have e (s : Nat) : (choose false).value s = bitAt s := by
    simp [Command.value,choose,Command.result]
  simp only [answer,history,program,e]
  rfl

abbrev Gate := Bool → Bool → Bool

def Valid (w : Nat) (g f : Gate) :=
  ∀ a b r c : Bool, let x := g a b ^^ r
    evaluate w a b r c = (x,f x c)

/-- The two optional trailing instructions label the last sample.
    The same statements hold for any longer continuation of this tape. -/
def source (w : Nat) (a b r c d : Bool) (m : Nat := 0) :=
  short (program a b r c d) (5+m) w

variable {w : Nat} {g f : Gate}

theorem Valid.measured (h : Valid w g f) (a b r c d : Bool) (m : Nat := 0) :
    let x := source w a b r c d m
    let v := g a b ^^ r
    run x 953 296 = a ∧ run x 3587 296 = b ∧
    run x 6221 296 = v ∧ run x 7059 150 = (!v) ∧
    run x 8855 296 = c ∧ run x 11489 296 = (f v c ^^ d) ∧
    run x 12327 150 = (!(f v c ^^ d)) := by
  let p := program a b r c d
  have eq := (evaluate_eq w a b r c).symm.trans (h a b r c)
  have left : answer p (startWord w) 2 = (g a b ^^ r) := congrArg Prod.fst eq
  have right : answer p (startWord w) 4 = (f (g a b ^^ r) c ^^ d) := by
    have z := congrArg Prod.snd eq
    change sample.value (history (program a b r c false) (startWord w) 4) = _ at z
    simp only [sample,Command.value,Command.result,Bool.xor_false] at z
    exact congrArg (· ^^ d) z
  have l := (short_active p w (by omega : 2<5+m)).observe.2.2.2.2.2
  have q := (short_active p w (by omega : 4<5+m)).observe.2.2.2.2.2
  rw [left] at l
  rw [right] at q
  exact ⟨(short_active p w (by omega : 0<5+m)).observe.2.2.2.2.2.1,
         (short_active p w (by omega : 1<5+m)).observe.2.2.2.2.2.1,
         l.1,l.2,(short_active p w (by omega : 3<5+m)).observe.2.2.2.2.2.1,q⟩

theorem same (w : Nat) (a b r c d s : Bool) (m : Nat) (j : Int) (ne : j≠296) :
    run (source w a b r c d m) 6221 j = run (source w a b s c d m) 6221 j := by
  refine sameShort (p:=program a b r c d) (q:=program a b s c d)
    w (by omega : 2 < 5+m) ?_ rfl j ne
  intro k lt diff
  match k with
  | 0 | 1 => rfl
  | 2 => contradiction
  | 3 | 4 | 5 | k+6 => rfl

theorem Valid.causal (h : Valid w g f) (a b r c d v : Bool) (m : Nat := 0) :
    let x := run (source w a b r c d m) 6221
    let z := applyBit x 296 v
    run z 2634 296 = c ∧ run z 5268 296 = (f v c ^^ d) := by
  let x := run (source w a b r c d m) 6221
  let s := g a b ^^ v
  have hs : (g a b ^^ s) = v := by
    unfold s
    cases g a b <;> cases v <;> decide
  have u := h.measured a b s c d m
  dsimp only at u
  rw [hs] at u
  have e : applyBit x 296 v = run (source w a b s c d m) 6221 := by
    funext j
    unfold applyBit
    split
    · subst j
      exact u.2.2.1.symm
    exact same w a b r c d s m j (by assumption)
  change run (applyBit x 296 v) 2634 296 = _ ∧ run (applyBit x 296 v) 5268 296 = _
  rw [e,←run_add,←run_add]
  exact ⟨u.2.2.2.2.1,u.2.2.2.2.2.1⟩


theorem implication : Valid 7533 (· ^^ ·) (fun x c => !x || c) := by
  unfold Valid
  decide +kernel

def nand (x y : Bool) := !(x && y)

/-- Both samples are NAND. Neither input nor the last output is inverted. -/
theorem double : Valid 1886975 nand nand := by
  unfold Valid
  decide +kernel

theorem nand_pair (a b c : Bool) :
    let x := source 1886975 a b false c false
    run x 953 296 = a ∧ run x 3587 296 = b ∧
    run x 6221 296 = nand a b ∧ run x 8855 296 = c ∧
    run x 11489 296 = nand (nand a b) c := by
  have h := double.measured a b false c false
  simp only [Bool.xor_false] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

theorem nand_input (a b c v : Bool) :
    let z := applyBit (run (source 1886975 a b false c false) 6221) 296 v
    run z 2634 296 = c ∧ run z 5268 296 = nand v c :=
  by simpa using double.causal a b false c false v

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write.Chain
