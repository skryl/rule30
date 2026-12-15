import Rule30.DoubleTapePentRadixArithmetic
import Rule30.DoubleTapePentRadixPeriod

/-!
Compare the same later observations after changing one command or
one stationary register bit. A common future division tape preserves
different register sums forever, and every adjacent pair of later
outputs contains at least one difference.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix
open Prime (Reg weight)
set_option Elab.async false

def Forever (p : Program) (i : Nat) := ∀ j, i≤j → (p j).div=true
def reset (x : Row) := Recurrent.toggle x (-2)
def changed (p : Program) (i : Nat) (x : Row) :=
  run ((p i).edit x) ((p i).period-(p i).date)

def Apart (p : Program) (j : Nat) (x y : Row) :=
  weight (read x)≠weight (read y) ∧
  ((p j).written x≠(p j).written y ∨
    (p (j+1)).written (run x (p j).period)≠(p (j+1)).written (run y (p j).period))

variable {p : Program} {i : Nat} {x y : Row} {q r : Reg}

theorem Ready.apart (a : Ready p i x q) (b : Ready p i y r)
    (v : weight q≠weight r) (d : (p i).div=true) : Apart p i x y := by
  rw [Apart,a.read,b.read,a.pin,b.pin,a.step.pin,b.step.pin,Pass.dest,Pass.dest,d]
  exact ⟨v,(Prime.persistent q r _ _ v).2⟩

theorem Ready.forever (a : Ready p i x q) (b : Ready p i y r)
    (v : weight q≠weight r) (d : Forever p i) (n : Nat) :
    Apart p (i+n) (run x (elapsed p i n)) (run y (elapsed p i n)) := by
  have h : placed p i n true := fun j lo _ => d j lo
  exact (a.end_state h).apart (b.end_state h) (Prime.different _ v) (d _ (by omega))

theorem Ready.every_pair (a : Ready p i x q) (d : Forever p i) (n : Nat) :
    let t := elapsed p (i+1) n
    Apart p (i+1+n) (run (run x (p i).period) t) (run (changed p i x) t) := by
  apply a.step.forever a.edited _ (fun j lo => d j (by omega))
  unfold Pass.dest Pass.flip
  simp only [d i (Nat.le_refl _)]
  exact Prime.disturb _ _

theorem single_reset (x : Row) (j : Int) : reset x j≠x j ↔ j= -2 :=
  Recurrent.toggle_one _ _ _

theorem Ready.reset (a : Ready p i x q) (v : q≠Prime.empty) :
    Ready p i (Radix.reset x) Prime.empty := by
  obtain ⟨f,g⟩ := Rewrite.signal a.2
  have e : x (-2)=true := f.trans (decide_eq_true (fun h => v ((zero _).mp h)))
  constructor
  · intro j hi
    rw [shift,Radix.reset,Recurrent.toggle,if_neg (by omega)]
    exact a.1 j hi
  constructor
  · intro j hj
    change j<2 at hj
    rw [Radix.reset,Recurrent.toggle]
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · change (if (-2:Int)= -2 then !x (-2) else x (-2))=false
      rw [if_pos rfl,e];rfl
    exact (show (if (-1:Int)= -2 then !x (-1) else x (-1))=true by rw [if_neg (by decide)];exact g)
  intro j lo hi
  change j≤0 at hi
  omega

theorem Ready.reset_forever (a : Ready p i x q) (v : q≠Prime.empty)
    (d : Forever p i) (n : Nat) :
    Apart p (i+n) (run x (elapsed p i n)) (run (Radix.reset x) (elapsed p i n)) := by
  apply a.forever (a.reset v) _ d
  exact fun h => v ((Prime.zero q).mp h)

theorem number_repeats (k : Nat) (d : Bool) (x n : Nat) (h : x<2^n) :
    Repeats (number k d x) n 1 := by
  refine ⟨by decide,fun i lo => ?_⟩
  have a : x<2^i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) lo)
  have b : x<2^(i+1) := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
  rw [number,number,Nat.div_eq_of_lt a,Nat.div_eq_of_lt b]

def board (k x n : Nat) :=
  compile (number k true x) n 1 (fun _ => Prime.empty)

theorem board_exact (k x n : Nat) (h : x<2^n) :
    let p := number k true x
    let y := (board k x n).row []
    let z := run y ((6684+44*k)*n)
    (z (-2)=false ↔ 3∣x) ∧ (3∣x → Prime.val (samples p reread 0 y n)=x/3) := by
  dsimp only [board]
  rw [(number_repeats k true x n h).built]
  exact number_third _ _ _ h

theorem intervention {m k : Nat} (h : Repeats p m k) (q : Reg) (i : Nat) (d : Forever p i) (n : Nat) :
    let y := (compile p m k (fun _ => q)).row []
    let x := run y (clock p i)
    let t := elapsed p (i+1) n
    (∀ j, (p i).edit x j≠run y (clock p i+(p i).date) j ↔ j=(p i).site) ∧
    Apart p (i+1+n) (run y (clock p (i+1+n))) (run (changed p i x) t) := by
  have a := h.run (fun _ => q) [] i
  dsimp only at a ⊢
  refine ⟨fun j => ?_,?_⟩
  · rw [run_add];exact Pass.single _ _ _
  have e := a.every_pair d n
  dsimp only at e
  rw [←run_add,←run_add,←Nat.add_assoc (clock p i),show clock p i+(p i).period=clock p (i+1) by rfl,
    show clock p (i+1)+elapsed p (i+1) n=clock p (i+1+n) by
    have := later p (i+1) n;unfold elapsed;omega] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix
