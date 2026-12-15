import Rule30.DoubleRelayFoldInput

/-!
Every group on the debit and credit passes has a physical register
interpretation. The returning Y is the doubled X with the actual
bias bit delivered by the preceding write.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Wire (Tape At flow low)

def bank (a n : Nat) (b : Bool) := slice n b (levels (a+n))
def bias (a : Nat) (q : Bool) : State := ⟨if q then .add else .keep,a,0⟩
def writeAt (n : Nat) := 65*n+52

variable {x : Row} {m a n i : Nat} {b q : Bool} {rs : Tape}

theorem spend {ds : Tape} (sz : ds.length=5) (same : ∀ r,flow ds r=r)
    (h : At m x (copies ds n rs) q) (l : i≤n) :
    At m (run x (65*i)) (copies ds (n-i) rs) q := by
  induction i generalizing n x with
  | zero => exact h
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [copies] at h
      have g := consume h
      rw [sz,same] at g
      rw [Nat.succ_sub_succ_eq_sub,show 65*(i+1)=13*5+65*i by omega,run_add]
      exact ih g (by omega)

theorem debit (h : At m x (bank a n b) q) (l : i≤n) :
    At m (run x (65*i)) (bank (a+i) (n-i) b) q ∧
    Live m (begin (a+i) (sum (sum (n-i) b) q)) (run x (65*i)) := by
  have v : At m (run x (65*i)) (bank (a+i) (n-i) b) q := by
    rw [bank,show a+i+(n-i)=a+n by omega]
    exact spend (ds:=unit) rfl unitBit (rs:=tail b++levels (a+n)) h l
  exact ⟨v,start (k:=.debit (a+i) (n-i) b) v⟩

theorem written (h : At m x (bank a n b) q) :
    At m (run x (writeAt n)) (0::levels (a+n)) (mix b q) ∧
    Live m (bias (a+n) (mix b q)) (run x (writeAt n)) := by
  have u := (debit h (i:=n) (by omega)).1
  rw [Nat.sub_self] at u
  let k := Part.debit (a+n) 0 b
  have w : stage k q 4 m (run x (writeAt n)) := by
    have p := consume (ds:=k.block.take 4) (rs:=k.block.drop 4++k.rest)
      (x:=run x (65*n)) (m:=m) (q:=q) (by
        rw [←List.append_assoc,List.take_append_drop,k.split.symm];exact u)
    have sz : (k.block.take 4).length=4 := rfl
    rw [sz] at p
    rw [writeAt,run_add];exact p
  have e : k.during q 4=bias (a+n) (mix b q) := by cases b <;> cases q <;> rfl
  refine ⟨?_,by rw [←e];exact .active (show 4<5 by decide) w⟩
  have r : k.rest=levels (a+n) := Part.landing _
  rw [stage,r] at w
  cases b <;> cases q <;> exact w

theorem arrive (h : At m x (levels a) q) : Live m ⟨.scan,a,q.toNat⟩ x := by
  rw [←Part.transfer]
  exact start (k:=Part.arrive a) (by rw [Part.landing];exact h)

theorem credit (h : At m x (levels a) q) (l : i<a) :
    At m (run x (65*i)) (copies back (a-i) (front a)) q ∧
    Live m ⟨.scan,a-i,sum i q⟩ (run x (65*i)) := by
  rw [positive a (by omega)] at h
  have v := spend (ds:=back) rfl backBit h (Nat.le_of_lt l)
  refine ⟨v,?_⟩
  have u := start (k:=.credit (a-i-1) i) (m:=m) (q:=q) (x:=run x (65*i)) (by
    rw [Part.tape,show a-i-1+1+i=a by omega,show a-i-1+1=a-i by omega];exact v)
  rwa [Part.start,show a-i-1+1=a-i by omega] at u

theorem restart (h : At m x (levels a) q) (p : 0<a) :
    At m (run x (65*a)) (front a) q ∧
    Live m (begin 0 (sum a q)) (run x (65*a)) := by
  rw [positive a p] at h
  have g := spend (ds:=back) rfl backBit h (Nat.le_refl _)
  rw [Nat.sub_self,copies] at g
  have u : At m (run x (65*a)) (Part.debit 0 (a/2) (low a)).tape q := by
    rw [Part.tape,Nat.zero_add];exact g
  refine ⟨g,?_⟩
  have v := start u
  rwa [Part.start,Part.half] at v

end Rule30.Two.Feedback.Five.Watch.Fold
