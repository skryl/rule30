import Rule30.SelectorSites

/-!
A symbolic wiring diagram. The symbol none denotes a constant cell
whose value is independent of all inputs. A named cell holds the
indicated variable itself for every valuation.
-/
namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

variable {α : Type}

def Wire : Option α → ((α → Bool) → Bool) → Prop
  | none,f => ∀ v w, f v=f w
  | some q,f => ∀ v, f v=v q

theorem constant (b : Bool) : Wire (α:=α) none (fun _ => b) := fun _ _ => rfl

def testWires : Product α → Nat → Option α
  | [],_ => none
  | (q,w)::p,i =>
    if i<588 then (if i=pin w then some q else none) else testWires p (i-588)

theorem test_route (a : Product α) (s : (α → Bool) → Tape) (i : Nat) :
    if i<588*a.length then
      Wire (testWires a i) (fun v => image (factors v a (s v)) i)
    else ∀v,image (factors v a (s v)) i=image (s v) (i-588*a.length) := by
  induction a generalizing i with
  | nil => simp [factors]
  | cons e a ih =>
    obtain ⟨q,w⟩ := e
    let baseline := image (cellTest w false (fun _ => false)) i
    have step (v : α → Bool) : image (factors v ((q,w)::a) (s v)) i =
        (if i<588 then if i=pin w then v q else baseline
         else image (factors v a (s v)) (i-588)) := draw _ _ _ _
    simp only [step,List.length_cons,testWires]
    by_cases l : i<588
    · rw [if_pos (by omega : i<588*(a.length+1)),if_pos l]
      simp only [if_pos l]
      by_cases h : i=pin w
      · simp only [if_pos h,Wire]
        exact fun _ => trivial
      · simp only [if_neg h]
        exact constant _
    simp only [if_neg l,show i<588*(a.length+1) ↔ i-588<588*a.length by omega,
      show i-588*(a.length+1)=i-588-588*a.length by omega]
    exact ih (i-588)

def resetLine := image (reset (fun _ => false))

theorem image_reset (s : Tape) (i : Nat) :
    image (reset s) i =
      (if i<384 then resetLine i else image s (i-384)) := by
  have g : Field.width Write.suffix=118 := rfl
  simp only [resetLine,reset,Write.slot,image_load,image_prefix,g,slow_draw]
  by_cases l : i<34
  · simp only [if_pos l,if_pos (show i<384 by omega)]
  by_cases m : i-34<118
  · simp only [if_neg l,if_pos m,if_pos (show i<384 by omega)]
  simp only [if_neg l,if_neg m,show i-34-118<232 ↔ i<384 by omega,
    show i-34-118-232=i-384 by omega]
  split <;> rfl

def taps : Terms α → Nat → Option α
  | [],_ => none
  | a::p,i =>
    if i<588*a.length then testWires a i else
    if i<lengthOf a.length then none else taps p (i-lengthOf a.length)

theorem routes (p : Terms α) (s : Tape) (i : Nat) :
    Wire (taps p i) (fun v => image (series v p s) i) := by
  induction p generalizing i with
  | nil => exact constant (image s i)
  | cons a p ih =>
    simp only [taps,series]
    have t := test_route a (fun v => reset (series v p s)) i
    by_cases h : i<588*a.length
    · rw [if_pos h]
      rwa [if_pos h] at t
    rw [if_neg h] at t ⊢
    simp only [t,image_reset,
      show i-588*a.length<384 ↔ i<lengthOf a.length by unfold lengthOf;omega,
      show i-588*a.length-384=i-lengthOf a.length by unfold lengthOf;omega]
    split
    · exact constant _
    exact ih _

theorem header (s t : Tape) (h : i<168) :
    steps (pad s) 8 i=steps (pad t) 8 i := by
  refine Machine.Fixed.tickSame (n:=168) ?_ 8 i h
  intro j l
  unfold pad Write.slot Write.load
  simp only [Rec.concat]
  split
  · rfl
  split
  · rfl
  exact Field.early _ _ _ _ (by change j-16-34<118;omega)

theorem layout (p : Terms α) (s : Tape) (i : Nat) :
    Wire (if i<168 then none else taps p (i-168))
      (fun v => steps (mount v p s) 8 i) := by
  by_cases h : i<168
  · rw [if_pos h]
    exact fun _ _ => header _ _ h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 168≤i)
  have e (v : α → Bool) : steps (mount v p s) 8 (168+j)=image (series v p s) j :=
    congrFun (display _) j
  simp only [if_neg h,Nat.add_sub_cancel_left,e]
  exact routes _ _ _

end Rule30.Selector
