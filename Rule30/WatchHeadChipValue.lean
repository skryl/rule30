import Rule30.WatchHeadChipInstall

/-! An arbitrarily long chain of sensitive data-dependent decisions.
The original run has no edits. Separate one-site substitutions test
whether a value used by the next operation is causal. -/
namespace Rule30.HeadChip
open Packet Plan.Packed Ruler
open HeadLift (Rail Quiet)

def alter (x : Row) (j : Int) (b : Bool) : Row :=
  fun i => if i=j+3 then b else x i

theorem Deck.other {x y : Row} {j : Int} {p : Nat} {s : Tape}
    (h : Deck x j p s) (g : ∀ i<j,y i=x i) : Deck y j p s := by
  intro n
  induction n generalizing j p s with
  | zero => trivial
  | succ n ih =>
    rw [band]
    constructor
    · intro k l
      rw [g _ (by omega),h.top k l]
    exact ih h.tail (fun i l => g i (by omega))

theorem Live.alter {x : Row} {j : Int} {q : Bool} {s : Tape}
    (h : Live x j q s) (b : Bool) : Live (HeadChip.alter x j b) j b s := by
  have m : ∀ a u : Bool,∀ i : Fin 5,
      (marker u).testBit i.val=if i.val=3 then u else (marker a).testBit i.val := by
    decide +kernel
  refine ⟨?_,h.2.other (fun i l => if_neg (by omega))⟩
  intro i l
  rw [HeadChip.alter,m q b ⟨i,l⟩,h.1 _ l]
  simp [show (↑i:Int)=3 ↔ i=3 by omega]

theorem branch (u : Job) {x : Row} {j : Int} {q : Bool} {s : Tape}
    (h : Live x j q (u.build s)) (b : Bool) :
    run (alter x j b) 510 (j-216)=u.act b ∧
    run (alter x j b) (cost (u.act b)) (j-959+↑(cost (u.act b)))=u.act b ∧
    Deck (frame (alter x j b) (cost (u.act b))) (j-962) 8 s := by
  have e := execute _ (h.alter b)
  have a := timed _ (h.alter b)
  refine ⟨?_,?_,a.2⟩
  · rw [show j-216=j-729+3+↑(510:Nat) by omega]
    exact e.raw
  rw [show j-959=j-962+3 by omega]
  exact a.raw

/-- Table 6 computes exclusive OR. The same sequence of three
opcodes is used for every bit and every position. -/
def parity (w : List Bool) : Program := w.map (fun d => ⟨6,d⟩)
def cold (_ : List Bool) := false

def odd : List Bool → Bool
  | [] => false
  | b::w => b ^^ odd w

theorem exclusive (q b : Bool) : Job.act ⟨6,b⟩ q=(q ^^ b) := by
  decide +revert +kernel

theorem parityResult (q : Bool) (w : List Bool) :
    answer q (parity w)=(q ^^ odd w) := by
  induction w generalizing q with
  | nil => cases q <;> rfl
  | cons b w ih =>
    rw [show parity (b::w)=⟨6,b⟩::parity w by rfl,answer,exclusive,ih,odd]
    cases q <;> cases b <;> cases odd w <;> rfl

theorem parityLamp (w : List Bool) :
    (∃ t,report ((install parity cold).row w) t) ↔ odd w=true := by
  rw [correct,parityResult]
  simp [cold]

theorem oddFlip (u v : List Bool) :
    odd (u++true::v)=(!odd (u++false::v)) := by
  induction u with
  | nil => simp [odd]
  | cons b u ih =>
    rw [List.cons_append,List.cons_append,odd,odd,ih]
    cases b <;> cases odd (u++false::v) <;> rfl

theorem sensitive (u v : List Bool) :
    (∃ t,report ((install parity cold).row (u++true::v)) t) ↔
      ¬∃ t,report ((install parity cold).row (u++false::v)) t := by
  rw [parityLamp,parityLamp,oddFlip]
  simp

theorem changed (u v : List Bool) (c : Bool) :
    let y := frame ((install parity cold).row (u++v)) (elapsed false (parity u))
    let j : Int := -962*↑u.length
    Live y j (odd u) (load (parity v) blank) ∧
    Live (frame (alter y j c) (elapsed c (parity v))) (j-962*↑v.length)
      (c ^^ odd v) blank := by
  have h := active parity cold (u++v)
  rw [show parity (u++v)=parity u++parity v by simp [parity],load_append] at h
  have a := carry (parity u) h
  rw [parityResult] at a
  simp only [parity,List.length_map,Int.zero_sub,←Int.neg_mul,cold,Bool.false_xor] at a
  refine ⟨a,?_⟩
  have d := carry (parity v) (a.alter c)
  rw [parityResult,show (parity v).length=v.length by simp [parity]] at d
  exact d

theorem late (w : List Bool) (a : odd w=true) :
    ∃ t,668*w.length≤t ∧ t≤finish (parity w) false ∧
      report ((install parity cold).row w) t ∧
      ∀ r<t,¬report ((install parity cold).row w) r := by
  have k := firstReport _ (active parity cold w) (by rw [parityResult,a];rfl)
  rwa [show (parity w).length=w.length by simp [parity]] at k

theorem unbounded (n : Nat) :
    ∃ w : List Bool,∃ t,n<t ∧ report ((install parity cold).row w) t ∧
      ∀ r<t,¬report ((install parity cold).row w) r := by
  have off : ∀ k : Nat,odd (List.replicate k false)=false := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,odd,ih]
  let w := true::List.replicate n false
  obtain ⟨t,l,_,e,q⟩ := late w (by simp [w,odd,off])
  simp only [w,List.length_cons,List.length_replicate] at l
  exact ⟨_,_,by omega,e,q⟩

end Rule30.HeadChip
