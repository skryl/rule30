import Rule30.DoubleRelayBobbinWeaveExample

/-! The difference between two tapes with the same length and
the same next instruction is transformed by one running XOR
followed by the selected odd spacing. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Prefix
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1200000

def bits : Word → Nat → Bool
  | [], _ => false
  | b::_, 0 => b
  | _::u, i+1 => bits u i

theorem outside (u : Word) : Vanish (bits u) u.length := by
  induction u with
  | nil => exact fun _ _ => rfl
  | cons b u ih =>
    rintro (_|i) h
    · simp at h
    rw [List.length_cons] at h
    exact ih _ (by omega)

theorem equal {u v : Word} (l : u.length=v.length)
    (z : ∀i,add (bits u) (bits v) i=false) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at l
    | cons a v =>
      have e : b=a := by
        have t := z 0
        simp [add,bits] at t
        exact t
      rw [e,ih (v:=v) (by simpa using l) (fun i => z (i+1))]

theorem sum_cons (b : Bool) (u : Word) (i : Nat) :
    sum (bits (b::u)) (i+1)=(b ^^ sum (bits u) i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sum,ih,Bool.xor_assoc];rfl

theorem prefixes_sum (u v : Word) (l : u.length=v.length) (p q : Bool)
    (h : parity p u=parity q v) (i : Nat) :
    add (bits (prefixes p u)) (bits (prefixes q v)) i=
      (p ^^ q ^^ sum (add (bits u) (bits v)) i) := by
  induction u generalizing v p q i with
  | nil =>
    cases v with
    | cons => simp at l
    | nil =>
      change p=q at h
      subst q
      rw [sum_add]
      simp [add,prefixes,bits]
  | cons b u ih =>
    cases v with
    | nil => simp at l
    | cons a v =>
      rw [prefixes,prefixes]
      cases i with
      | zero =>
        change ((p ^^ b) ^^ (q ^^ a))=((p ^^ q) ^^ (b ^^ a))
        exact (by decide : ∀s t z w : Bool,((s ^^ z) ^^ (t ^^ w))=((s ^^ t) ^^ (z ^^ w))) _ _ _ _
      | succ i =>
        have e := ih v (by simpa using l) (p ^^ b) (q ^^ a) h i
        rw [sum_add] at e
        rw [sum_add,add,add,sum_cons,sum_cons]
        refine e.trans ?_
        rw [add]
        exact (by decide : ∀s t z w j k : Bool,
          ((s ^^ z) ^^ (t ^^ w) ^^ (j ^^ k))=(s ^^ t ^^ ((z ^^ j) ^^ (w ^^ k)))) _ _ _ _ _ _

theorem inserts (p : Bool) (u : Word) : bits (stretch p u)=spread p (bits u) := by
  funext i
  induction u generalizing i with
  | nil => simp [stretch,bits,spread]
  | cons b u ih =>
    rw [stretch,List.flatMap_cons,←stretch]
    by_cases h : i<scale p
    · cases p with
      | false =>
        have e : i=0 ∨ i=1 ∨ i=2 := by simp [scale] at h;omega
        rcases e with rfl|rfl|rfl <;> rfl
      | true =>
        have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by simp [scale] at h;omega
        rcases e with rfl|rfl|rfl|rfl|rfl <;> rfl
    let j := i-scale p
    rw [show i=j+scale p by unfold j;omega,
      show bits (cell p b++stretch p u) (j+scale p)=bits (stretch p u) j by cases p <;> rfl,
      ih,spread,spread,Nat.add_mod_right,
      show (j+scale p)/scale p=j/scale p+1 by cases p <;> simp [scale] <;> omega,bits]

theorem transduced (p : Bool) (u v : Word) (l : u.length=v.length)
    (h : parity false u=parity false v) :
    add (bits (stretch p (prefixes false u))) (bits (stretch p (prefixes false v)))=
      spread p (sum (add (bits u) (bits v))) := by
  rw [inserts,inserts]
  funext i
  rw [add,spread,spread,spread]
  split
  · exact (prefixes_sum _ _ l false false h _).trans (by simp)
  rfl

end Rule30.DoubleRelay.Bobbin.Weave.Prefix
