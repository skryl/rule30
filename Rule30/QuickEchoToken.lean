import Rule30.QuickDispatchRound

/-!
Two of the selected commands have a latch carrying the answer
three ticks later. Each such command computes NOT of its first
input by applying NAND with its second input high. The same word
test works again after either possible latch value.
-/
namespace Rule30.Quick.Dispatch.Feed
open Return (start resume Safe)

def token (b : Bool) := label (!b) true
def code (x : Nat) := (sweep x 1)%256
def enabled (x : Nat) := code x==120 || code x==28
def data (x : Nat) := code x==120

private theorem local_ok : ∀ j : Fin 512, Ready j.val →
    (enabled j.val=(tagged j.val && Pace.secondBit j.val)) ∧
    (enabled j.val=true → data j.val=(!Pace.firstBit j.val)) := by decide +kernel

variable {x : Nat} {v : Bool}

theorem valid (r : Ready x) :
    enabled x=(tagged x && Pace.secondBit x) ∧
    (enabled x=true → data x=(!Pace.firstBit x)) := by
  let y := x%512
  have a : Agree x y 9 := Agree.truncate x 9
  have b : Agree (sweep x 1) (sweep y 1) 8 := a.sweep
  have c : code x=code y := by
    apply Nat.eq_of_testBit_eq
    intro i
    change ((sweep x 1)%2^8).testBit i=((sweep y 1)%2^8).testBit i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases h : i<8
    · rw [b _ h]
    simp [h]
  have t : tagged x=tagged y := by
    unfold tagged enable
    simp only [a 0 (by decide),b 2 (by decide),b 3 (by decide),b 4 (by decide),
      b 5 (by decide),b 6 (by decide),b 7 (by decide)]
  have u : Ready y := by
    unfold Ready
    rw [←a 0 (by decide),←a 1 (by decide),←a 2 (by decide)]
    exact r
  unfold enabled data Pace.firstBit Pace.secondBit
  rw [c,t,b 2 (by decide),b 3 (by decide)]
  exact local_ok ⟨y,Nat.mod_lt _ (by decide)⟩ u

theorem decode (r : Ready x) (b : Bool) :
    (enabled x=true ∧ data x=b) ↔
    (tagged x=true ∧ Pace.firstBit x=(!b) ∧ Pace.secondBit x=true) := by
  obtain ⟨u,q⟩ := valid r
  constructor
  · rintro ⟨e,rfl⟩
    rw [q e,Bool.not_not]
    rw [u,Bool.and_eq_true] at e
    exact ⟨e.1,rfl,e.2⟩
  rintro ⟨a,f,g⟩
  have e : enabled x=true := by rw [u,a,g];rfl
  exact ⟨e,by rw [q e,f,Bool.not_not]⟩

theorem timing (r : Safe x) (t : Nat) (b : Bool) :
    (token b).fires (run (start x) t) ↔ ∃ i, t=5+8*i ∧
      enabled (word (resume x) i)=true ∧ data (word (resume x) i)=b := by
  rw [token,timed r]
  exact exists_congr fun i => and_congr Iff.rfl (decode (r.2.stable i) b).symm

def search (accept : Nat → Nat → Bool) (x time : Nat) : Nat → Bool
  | 0 => false
  | k+1 => if enabled x then accept x time
    else search accept (Return.leap x) (time+8) k

theorem sound {k t : Nat} {ok : Nat → Nat → Bool} (a : search ok x t k=true) :
    ∃ i, i<k ∧ enabled (word x i)=true ∧ ok (word x i) (t+8*i)=true ∧
    ∀ j<i, enabled (word x j)=false := by
  induction k generalizing x t with
  | zero => contradiction
  | succ k ih =>
    rw [search] at a
    by_cases e : enabled x=true
    · rw [if_pos e] at a
      exact ⟨0,by omega,e,a,by simp⟩
    rw [if_neg e,Return.leap_eq] at a
    obtain ⟨i,l,m,u,w⟩ := ih a
    refine ⟨1+i,by omega,?_⟩
    rw [word_add,show t+8*(1+i)=t+8+8*i by omega]
    refine ⟨m,u,?_⟩
    intro j h
    cases j with
    | zero => exact Bool.eq_false_iff.mpr e
    | succ j => rw [Nat.add_comm,word_add];exact w j (by omega)

def edit (u : Row) (t : Nat) (v : Bool) := put (run u (t+3)) v

structure First (u : Row) (t : Nat) (b : Bool) : Prop where
  token : (Feed.token b).fires (run u t)
  earlier : ∀ i, i<t → ∀ c, ¬(Feed.token c).fires (run u i)
  loop : Feedback (run u t) (!b) true
  latch : run u (t+3) 2=b
  actual : Echo (run u (t+3)) b
  comparison : ∀ v, Echo (edit u t v) v

theorem receipt (r : Safe x) {i : Nat} (e : enabled (word (resume x) i)=true)
    (w : ∀ j<i, enabled (word (resume x) j)=false) :
    First (start x) (5+8*i) (data (word (resume x) i)) := by
  let d := data (word (resume x) i)
  have m := (timing r (5+8*i) d).mpr ⟨i,rfl,e,rfl⟩
  have a := responds (p:=!d) (q:=true) r m
  have b : nand (!d) true=d := by cases d <;> rfl
  refine ⟨m,?_,a,?_,?_,?_⟩
  · intro t lt c z
    obtain ⟨j,l,h,_⟩ := (timing r _ _).mp z
    exact Bool.noConfusion (h.symm.trans (w j (by omega)))
  · rw [run_add]
    exact (a.2.2 rfl).1.trans b
  · rw [run_add]
    have h := a.1;rw [b] at h;exact h
  intro z
  rw [edit,run_add]
  exact (a.2.2 rfl).2 z

def replace (x : Nat) (v : Bool) := capture (sweep x 4) v

theorem replace_ok (r : Safe x) {i : Nat} (e : enabled (word (resume x) i)=true) (v : Bool) :
    edit (start x) (5+8*i) v=start (replace (word (resume x) i) v) ∧
    Safe (replace (word (resume x) i) v) := by
  have a := r.2.stable i
  have m := (recognize a _ _).mpr ((decode a _).mp ⟨e,rfl⟩)
  have b := (facts (bits a m) v).2.1
  refine ⟨?_,b⟩
  rw [edit,show 5+8*i+3=4+(8*i+4) by omega,run_add,r.entry.1,run_add,r.2.round,
    a.partial 4 (by decide),capture_state]
  rfl

end Rule30.Quick.Dispatch.Feed
