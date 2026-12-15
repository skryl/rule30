import Rule30.DoubleRelaySkipRepeated

/-!
Read Y locally within its own strip, including a completely
silent strip. This method finishes before that strip can write
its exit sign. A later intervention cannot affect the result.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At site Tape)
open Fixed (Bits)

set_option maxRecDepth 2500 in
inductive Scan : Row → Int → Nat → Nat → Bool → Prop where
  | last {x s} (e : op x s=.last) : Scan x s 0 0 true
  | choose {x s b} (e : op x s=.choose b) : Scan x s 0 0 b
  | idle {x s k n b} (e : op x s=.idle) (f : Scan (run x 143) (s-99) k n b) :
      Scan x s (k+1) n b
  | debit {x s k n b} (e : op x s=.debit) (f : Scan (run x 143) (s-99) k n b) :
      Scan x s (k+1) (n+1) b

def balance (x : Row) (s : Int) (n : Nat) (b : Bool) :=
  if x s then n else b.toNat+2*n

def Register (x : Row) (s : Int) (k v : Nat) :=
  ∃ n b, Scan x s k n b ∧ balance x s n b=v

variable {m k n j i : Nat} {x y : Row} {s : Int} {q r b c : Bool}
variable {ys bs : Bits} {ps : List Task} {ds : Tape}

theorem Scan.unique (a : Scan x s k n b) (e : Scan x s j i c) : k=j ∧ n=i ∧ b=c := by
  induction a generalizing j i c with
  | last h =>
    cases e <;> first | exact ⟨rfl,rfl,rfl⟩ | simp_all
  | choose h =>
    cases e <;> simp_all
  | idle h _ ih =>
    cases e with
    | idle _ f => simpa using ih f
    | _ => simp_all
  | debit h _ ih =>
    cases e with
    | debit _ f => simpa using ih f
    | _ => simp_all

theorem Register.unique (a : Register x s k n) (e : Register x s j i) : k=j ∧ n=i := by
  obtain ⟨v,b,h,rfl⟩ := a
  obtain ⟨w,c,g,rfl⟩ := e
  obtain ⟨rfl,rfl,rfl⟩ := h.unique g
  exact ⟨rfl,rfl⟩

theorem Many.scan (a : Many .debit n ps)
    (h : At m x (tape ps++((Task.choose b).record++ds)) q) :
    Scan x (site m (tape ps++((Task.choose b).record++ds)).length) ps.length n b := by
  induction a generalizing x q with
  | nil => exact .choose (identify (u:=.choose b) (ds:=ds) h).1
  | idle _ ih =>
    rw [consTape,List.append_assoc] at h ⊢
    exact .idle (identify h).1 (by rw [drift];exact ih (move h))
  | more _ ih =>
    rw [consTape,List.append_assoc] at h ⊢
    exact .debit (identify h).1 (by rw [drift];exact ih (move h))

theorem register (e : Frame.Peak ys) (h : At m x (tape (route ys)) q) :
    Register x (address m ys) (2^ys.tail.length-1) (amount ys q) := by
  have v : x (address m ys)=q := h.bit
  cases e with
  | one =>
    refine ⟨0,true,?_,?_⟩
    · rw [address,route,levels,List.singleton_append,consTape] at *
      exact .last (identify h).1
    rw [balance,v];cases q <;> rfl
  | @more ys b p =>
    cases ys with
    | nil => exact False.elim (p.nonempty rfl)
    | cons c bs =>
      refine ⟨value (c::bs),b,?_,?_⟩
      · rw [address,unfoldRoute,level,front,List.append_assoc,List.append_assoc,List.singleton_append,
          tape,List.flatMap_append,List.flatMap_cons,List.tail_cons,
          ←bankLength .debit,Nat.add_sub_cancel] at *
        exact (strip .debit _).scan h
      rw [balance,v];cases q <;> rfl

theorem Fork.registers (h : Fork m ys x y q) :
    let s := address m ys
    let k := 2^ys.tail.length-1
    Register x s k (amount ys q) ∧ Register y s k (amount ys (!q)) :=
  ⟨register h.peak h.ordinary.ready,register h.peak h.altered.ready⟩

theorem beforeWrite (b c : Bool) (bs : Bits) :
    143*(2^(c::bs).length-1)<lastTick b c bs+141 := by
  have h := lastTime b c bs
  have := Nat.two_pow_pos bs.length
  rw [List.length_cons,Nat.pow_succ]
  unfold duration at h
  omega

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
