import Rule30.DoubleRelayFixedBoard

/-!
With X initially zero, all binary Y inputs run on the same geometry
at a fixed width. A fixed split can instead assign the upper bits
to X in units of a power of two and the lower bits to Y.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column (detects initialPair)
open Wire (Tape At flow)

theorem joinValue (ys xs : Bits) :
    value (ys++xs)=value ys+2^ys.length*value xs := by
  induction ys with
  | nil => simp [value]
  | cons b ys ih =>
    rw [List.cons_append,value,value,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,
      Nat.mul_assoc];omega

theorem addBit (b : Bool) (bs : Bits) : tm (value (b::bs))=mix b (tm (value bs)) := by
  rw [digit,(tailValue b bs).1,(tailValue b bs).2]

theorem joinBits (ys xs : Bits) :
    tm (value (ys++xs))=mix (tm (value ys)) (tm (value xs)) := by
  induction ys with
  | nil =>
    have z : tm (value [])=false := by rw [value,tm,dif_pos rfl]
    rw [List.nil_append,z];rfl
  | cons b ys ih => rw [List.cons_append,addBit,addBit b ys,ih,assoc]

theorem load (a n : Nat) (b q : Bool) (bs : Bits) (e : a+n=value bs) :
    sim.Rel (begin a (sum (sum n b) q)) (data (b::bs) q) :=
  ⟨_,start (k:=.debit a n b) (q:=q) ⟨_,supply _ _,place _ _ _ _ e⟩⟩

theorem binary (w : Bits) : sim.Rel (begin 0 (value w)) (encoder.row w) := by
  rw [row,seed]
  cases w with
  | nil => exact load 0 0 false false [] rfl
  | cons q w =>
    cases w with
    | nil =>
      have h := load 0 0 false q [] rfl
      simp [value,gate,high,sum] at h ⊢;exact h
    | cons b bs =>
      have h := load 0 (value bs) b q bs (Nat.zero_add _)
      rw [gate,high,value,value,show q.toNat+2*(b.toNat+2*value bs)=sum (sum (value bs) b) q by
        unfold sum;omega]
      exact h

theorem pair (q b : Bool) (ys xs : Bits) :
    let w := q::b::(ys++xs)
    let x := encoder.row w
    let a := 2^ys.length*value xs
    let y := value (q::b::ys)
    let r := mix (tm (value xs)) (tm y)
    let t := time (ys.length+xs.length+1)
    sim.Rel (begin a y) x ∧
    (Halts (step table) (stopped table) (begin a y) ↔ Window.alarm.eventually x) ∧
    (Window.alarm.eventually x ↔ detects x) ∧
    (detects x ↔ r=true) ∧
    (r=true → initialPair x t ∧ Window.alarm.fires (run x t) ∧
      ∀ j<t,¬Window.alarm.fires (run x j)) := by
  have u : encoder.row (q::b::(ys++xs))=data (b::(ys++xs)) q := by rw [row,seed];rfl
  have r := load (2^ys.length*value xs) (value ys) b q (ys++xs)
    (by rw [joinValue,Nat.add_comm])
  have v : sum (sum (value ys) b) q=value (q::b::ys) := by rw [value,value];unfold sum;omega
  rw [v] at r
  have e : mix (tm (value (b::(ys++xs)))) q=mix (tm (value xs)) (tm (value (q::b::ys))) := by
    rw [addBit,joinBits,addBit q,addBit b ys]
    cases b <;> cases q <;> cases tm (value xs) <;> cases tm (value ys) <;> rfl
  have h := signal (b::(ys++xs)) q
  rw [e,List.length_cons,List.length_append] at h
  dsimp only
  rw [u]
  exact ⟨r,sim.correct r,h.ever.trans h.hears.symm,h.hears,fun v =>
    ⟨(h.sound v).1,(h.sound v).2,h.quiet⟩⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
