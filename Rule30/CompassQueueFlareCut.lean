import Rule30.CompassBellCrestRelay

/-! Two exact ten-bit wave profiles alternate on every 13-site
passage. A transient third word joins the second profile after five ticks.
All tolerate arbitrary extensions to the east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
open Center.Reverse (word)

def profile (b : Bool) := if b then 800 else 320

def PulseAt (x : Row) (a : Int) (b : Bool) :=
  Base x a 47 ∧ word x a 10=profile b

private def fronts (b : Bool) (t : Nat) : List Nat :=
  (if b then
    [[800, 544],
    [496, 880],
    [49, 561],
    [90, 602, 858],
    [406, 918, 662],
    [242, 754],
    [60, 572],
    [71, 583, 839],
    [465, 721, 977],
    [90, 602],
    [406, 918],
    [242, 754],
    [62, 574],
    [66, 578, 834],
    [461, 717, 973],
    [117, 629],
    [296, 808],
    [492, 1004],
    [79],
    [241, 753],
    [52, 564],
    [86, 598, 854],
    [423, 679, 935],
    [184, 696],
    [281, 793],
    [431, 943],
    [320]]
  else
    [[320],
    [352, 864],
    [609],
    [946],
    [318],
    [450, 962],
    [204],
    [375, 887],
    [545],
    [882],
    [574],
    [834],
    [718],
    [626],
    [829],
    [453],
    [216],
    [332, 844],
    [751],
    [545],
    [740],
    [574],
    [647],
    [712],
    [249],
    [271, 783],
    [800]]).getD t []

private def Keeps (x : Row) (a p : Int) (l : List Nat) :=
  Base x a p ∧ word x a 10 ∈ l

private def Safe (p : Int) (d : Bool) (l r : List Nat) : Bool :=
  l.all (fun w => [w,w+1024].all fun v =>
    decide (d=true ∨ bit (p-1)=true ∨ v.testBit 0=bit p) &&
      decide (Flare.pass 10 p d v ∈ r))

private theorem next {x : Row} {a p : Int} {d : Bool} {l r : List Nat}
    (h : Keeps x a p l) (e : Safe p d l r=true) :
    Keeps (Rule30.step x) (a-back d) (p+39-back d) r := by
  have z : word x a 11 ∈ [word x a 10,word x a 10+1024] := by
    have u := Center.Reverse.crop x a 10
    have g : word x a 11<2048 := Center.Reverse.short ..
    change word x a 11%1024=word x a 10 at u
    simp
    omega
  rw [Safe,List.all_eq_true] at e
  have u := List.all_eq_true.mp (e _ h.2) _ z
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at u
  constructor
  · apply h.1.next
    rw [Center.word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at u
    exact u.1
  have c : x (a-1)=bit (p-1) := by rw [h.1 _ (by omega),show p+(a-1-a)=p-1 by omega]
  have f : x (a-2)=bit (p-2) := by rw [h.1 _ (by omega),show p+(a-2-a)=p-2 by omega]
  have g := u.2
  cases d
  · have w := Center.Masks.word_next x (a-1) 10
    rw [Int.sub_add_cancel,c] at w
    rw [back,if_neg (by decide),Int.sub_zero,w]
    exact g
  have w := Center.Masks.word_next x (a-2) 10
  rw [show a-2+1=a-1 by omega,show word x (a-1) (10+1)=(x (a-1)).toNat+2*word x (a-1+1) 10 from rfl,f,c,Int.sub_add_cancel] at w
  rw [back,if_pos rfl,w]
  rw [Flare.pass,if_pos rfl,show 11=10+1 from rfl,Center.Reverse.crop] at g
  exact g

private theorem valid : ∀ b : Bool, ∀ t : Fin 26,
    Safe (Flare.phase t.val) (decide (t.val%2=1))
      (fronts b t.val) (fronts b (t.val+1))=true := by decide +kernel

variable {x : Row} {a : Int} {b : Bool}

private theorem stage (h : Base x a 47 ∧ word x a 10 ∈ fronts b 0) (t : Nat) (l : t≤26) :
    Keeps (run x t) (center a t) (Flare.phase t) (fronts b t) := by
  induction t with
  | zero =>
    rw [run,show center a 0=a by simp [center]]
    exact h
  | succ t ih =>
    have u := next (ih (by omega)) (valid b ⟨t,by omega⟩)
    have d : center a t-back (decide (t%2=1))=center a (t+1) := by
      unfold center back
      split <;> rename_i g <;> simp only [decide_eq_true_eq] at g <;> omega
    have p : Flare.phase t+39-back (decide (t%2=1))=Flare.phase (t+1) := by
      unfold Flare.phase back
      split <;> rename_i g <;> simp only [decide_eq_true_eq] at g <;> omega
    rw [run,←d,←p]
    exact u

theorem travelFrom (h : Base x a 47)
    (g : word x a 10=profile b ∨ (b=true ∧ word x a 10=544)) :
    PulseAt (run x 26) (a-13) (!b) := by
  have e : word x a 10 ∈ fronts b 0 := by
    rcases g with u|⟨rfl,u⟩ <;> rw [u]
    · cases b <;> decide +kernel
    decide +kernel
  have v := stage (b:=b) ⟨h,e⟩ 26 (by decide)
  rw [show center a 26=a-13 by unfold center;omega] at v
  have s : ∀ b : Bool,fronts b 26=[profile (!b)] := by decide +kernel
  exact ⟨v.1.phase (by decide),List.mem_singleton.mp (by rw [←s];exact v.2)⟩

theorem PulseAt.travel (h : PulseAt x a b) :
    PulseAt (run x 26) (a-13) (!b) := travelFrom h.1 (.inl h.2)

theorem PulseAt.flight (h : PulseAt x a b) (k : Nat) :
    PulseAt (run x (26*k)) (a-13*↑k) (b ^^ decide (k%2=1)) := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [Nat.mul_succ,run_add,show a-13*↑(k+1:Nat)=a-13*↑k-13 by omega,
      show (b ^^ decide ((k+1)%2=1))=(!(b ^^ decide (k%2=1))) by
        rcases (show k%2=0 ∨ k%2=1 by omega) with c|c <;>
          cases b <;> simp [Nat.add_mod,c]]
    exact ih.travel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
