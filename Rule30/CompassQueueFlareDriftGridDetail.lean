import Rule30.CompassQueueFlareDriftGridRun

/-! Track a ten-bit window through the command row. The ninth bit matters for diagnosing an edit to the first low. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Center.Reverse (word)

def casesAt : List (List Nat) := [
  [320,800], [352,496,864], [49,609], [90,602,946], [318,406,918],
  [242,450,754,962], [60,204,572], [71,375,583,839,887], [465,545,721,977],
  [90,602,882], [406,574,918], [242,754,834], [62,574,718], [66,578,626,834],
  [461,717,829,973], [117,453,629], [216,296,808], [332,492,844,1004]]

def Panel (n : Nat) (x : Row) (a p : Int) (l : List Nat) :=
  Base x a p ∧ word x a n ∈ l

def StepOK (n : Nat) (p : Int) (d : Bool) (l r : List Nat) : Bool :=
  l.all (fun w => [w,w+2^n].all fun v =>
    decide (d=true ∨ bit (p-1)=true ∨ v.testBit 0=bit p) &&
      decide (Flare.pass n p d v ∈ r))

theorem Panel.move {n : Nat} {x : Row} {a p : Int} {d : Bool} {l r : List Nat}
    (h : Panel n x a p l) (e : StepOK n p d l r=true) :
    Panel n (Rule30.step x) (a-back d) (p+39-back d) r := by
  have z : word x a (n+1) ∈ [word x a n,word x a n+2^n] := by
    have u := Center.Reverse.crop x a n
    have g := Center.Reverse.short x a (n+1)
    rw [Nat.pow_succ] at g
    rw [←u]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    by_cases r : word x a (n+1)<2^n
    · exact .inl (Nat.mod_eq_of_lt r).symm
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    right;omega
  rw [StepOK,List.all_eq_true] at e
  have u := List.all_eq_true.mp (e _ h.2) _ z
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at u
  constructor
  · apply h.1.next
    rw [Center.word_bit _ _ (by omega),Int.natCast_zero,Int.add_zero] at u
    exact u.1
  have c : x (a-1)=bit (p-1) := by rw [h.1 _ (by omega),show p+(a-1-a)=p-1 by omega]
  have f : x (a-2)=bit (p-2) := by rw [h.1 _ (by omega),show p+(a-2-a)=p-2 by omega]
  have g := u.2
  cases d
  · have w := Center.Masks.word_next x (a-1) n
    rw [Int.sub_add_cancel,c] at w
    rw [back,if_neg (by decide),Int.sub_zero,w]
    exact g
  have w := Center.Masks.word_next x (a-2) n
  rw [show a-2+1=a-1 by omega,word,f,c,Int.sub_add_cancel] at w
  rw [back,if_pos rfl,w]
  rw [Flare.pass,if_pos rfl,Center.Reverse.crop] at g
  exact g

def listAt (t : Nat) := casesAt.getD t []

theorem checks : ∀i : Fin 17,
    StepOK 10 (Flare.phase i.val) (decide (i.val%2=1))
    (listAt i.val) (listAt (i.val+1))=true := by decide +kernel

theorem detail (h : Cut.PulseAt x 9 b) (l : t≤17) :
    Panel 10 (run x t) (center 9 t) (Flare.phase t) (listAt t) := by
  induction t with
  | zero =>
    rw [run]
    refine ⟨h.1,?_⟩
    rw [show center 9 0=9 by decide,h.2]
    cases b <;> decide
  | succ t ih =>
    have z := (ih (by omega)).move (checks ⟨t,by omega⟩)
    dsimp only at z
    have a : back (decide (t%2=1))=↑((t+1)/2)-↑(t/2) := by
      unfold back
      split <;> simp_all only [decide_eq_true_eq] <;> omega
    rw [a,show center 9 t-(↑((t+1)/2)-↑(t/2))=center 9 (t+1) by unfold center;omega,
      show Flare.phase t+39-(↑((t+1)/2)-↑(t/2))=Flare.phase (t+1) by unfold Flare.phase;omega] at z
    exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
