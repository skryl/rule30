import Rule30.DoubleTapePentTrain

/-!
A common fixed-exterior, all-time detector at the end of any
finite sequence. The arithmetic trajectory is unchanged through
the last bank, with all intermediate values available.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic
open Two.Feedback
set_option Elab.async false

namespace Train

abbrev Test := State → Bool
def select (f : Test) (q : State) : State := if f q then 0 else 1
def monitor (u : Train) (n : Nat) (f : Test) : Stream := fun i =>
  if i<u.offset n then u.script i else table (select f)
def word (u : Train) (n : Nat) (f : Test) (q : State) :=
  Report.word (u.monitor n f) (u.offset n+1) q
def closing (u : Train) (n : Nat) := u.date n+13132

variable {u : Train} {q : State} {i n h : Nat}

theorem matches_at (u : Train) (f : Test) (q : State) (le : i≤u.offset n) :
    Stream.clock (u.monitor n f) i=Stream.clock u.script i ∧
    Stream.state (u.monitor n f) q i=Stream.state u.script q i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [Stream.clock,Stream.clock,Stream.state,Stream.state,a,b,monitor,if_pos (by omega)]
    exact ⟨rfl,rfl⟩

theorem track (u : Train) (n : Nat) (f : Test) (q : State) :
    Track u.script q (u.word n f q) (u.offset n) := by
  have t := Track.finite (u.monitor n f) q (u.offset n+1)
  refine ⟨?_,?_⟩
  · intro j le
    have a := t.mode j (by omega)
    obtain ⟨e,b⟩ := u.matches_at f q le
    rw [e,b] at a
    exact a
  intro j lt
  obtain ⟨v,a⟩ := t.load j (by omega)
  rw [(u.matches_at f q (Nat.le_of_lt lt)).1,monitor,if_pos lt] at a
  exact ⟨v,a⟩

theorem fits (u : Train) (n : Nat) (f : Test) :
    Report.fits (u.monitor n f) (u.offset n+1) := by
  intro i _
  rw [monitor]
  split
  · rw [u.duration];decide
  rw [table_period];decide

theorem time (u : Train) (n : Nat) (f : Test) :
    Report.time (u.monitor n f) (u.offset n+1)=u.closing n := by
  rw [Report.time,Stream.clock,(u.matches_at f 0 (Nat.le_refl _)).1,u.clock,monitor,
    if_neg (by omega),table_period,Nat.add_assoc]
  rfl

theorem exact_time (u : Train) (n : Nat) (f : Test) (q : State) (t : Nat) :
    Report.alarm.fires (run (u.word n f q) t) ↔ t=u.closing n ∧ f (u.phase q n)=true := by
  rw [word,Report.exact_time (u.fits n f),u.time,Stream.state,
    (u.matches_at f q (Nat.le_refl _)).2,u.control,monitor,if_neg (by omega),table_next,select]
  cases f (u.phase q n) <;> simp

theorem single (u : Train) (n : Nat) (f : Test) (j : Int) :
    u.word n f 0 j≠u.word n f 4 j ↔ j= -2 := by
  rw [word,word,Report.word,Report.word]
  split
  · simp;omega
  exact Pent.single _ _

theorem encode (v : List Bool → Train) (n : List Bool → Nat) (f : Test) (q : State)
    (w : List Bool) :
    (Report.encoder (fun t => (v t).monitor (n t) f)
      (fun t => (v t).offset (n t)+1) (fun _ => q)).row w=(v w).word (n w) f q :=
  Report.physical _ _ _ _

end Train

structure Job where
  x : Bank
  y : Bank

namespace Job

def train (u : Job) : Train := ⟨fun i => if i=0 then u.x else u.y⟩
def input (u : Job) (f : Train.Test) (q : State) := u.train.word 2 f q
def request (u : Job) (q : State) := Limb.failed q u.x.amount
def result (u : Job) (q : State) := Limb.failed (u.request q) u.y.amount
def date (u : Job) := u.x.time+u.y.time+13132
def accept : Train.Test := fun q => decide (q=4)

theorem enough (u : Job) : u.result 4=4 ↔ min u.x.amount 4≤u.y.amount := by
  rw [result,failure,request,Arithmetic.request]

theorem when (u : Job) : u.train.closing 2=u.date := by
  rw [Train.closing,Train.next,Train.next]
  change 0+u.x.time+u.y.time+13132=_
  rw [Nat.zero_add]
  rfl

theorem exact_time (u : Job) (f : Train.Test) (q : State) (t : Nat) :
    Report.alarm.fires (run (u.input f q) t) ↔ t=u.date ∧ f (u.result q)=true := by
  rw [input,Train.exact_time,when]
  rfl

theorem exact (u : Job) (t : Nat) :
    Report.alarm.fires (run (u.input accept 4) t) ↔ t=u.date ∧ min u.x.amount 4≤u.y.amount := by
  rw [u.exact_time,accept,decide_eq_true_eq,u.enough]

theorem pin (u : Job) (f : Train.Test) (j : Int) :
    u.input f 0 j≠u.input f 4 j ↔ j= -2 := Train.single _ _ _ _

theorem launch (u : Job) (f : Train.Test) (q : State) :
    let a := u.input f q
    let b := run a u.x.time
    u.x.trace a q u.x.n ∧ Pent.read b=u.request q ∧
    u.y.trace b (Pent.read b) u.y.n ∧ Pent.read (run b u.y.time)=u.result q := by
  have t := u.train.track 2 f q
  have x := u.train.block (h:=0) t (Nat.le_of_lt (u.train.grows 1))
  have y := u.train.block (h:=1) t (Nat.le_refl _)
  have e : u.train.date 1=u.x.time := by
    rw [Train.next]
    exact Nat.zero_add _
  have b : u.train.date 2=u.x.time+u.y.time := by rw [Train.next,e];rfl
  dsimp only at x y ⊢
  rw [e] at x
  rw [e,b,run_add] at y
  have l : Pent.read (run (u.input f q) u.x.time)=u.request q := x.2.2
  rw [l]
  exact ⟨x.2.1,rfl,y.2.1,y.2.2⟩

theorem values (u : Job) (f : Train.Test) :
    let a := u.input f 4
    let b := run a u.x.time
    let r := Pent.read b
    r.val=min u.x.amount 4 ∧ (Pent.read (run b u.y.time)=4 ↔ r.val≤u.y.amount) ∧
    u.x.word a Five.Fourth.source=u.x.bits ∧ u.y.word b Five.Fourth.source=u.y.bits ∧
    (value (u.x.word a (Limb.write 3))+4)%u.x.modulus=u.x.amount ∧
    (value (u.y.word b (Limb.write 3))+r.val)%u.y.modulus=u.y.amount := by
  obtain ⟨a,b,c,d⟩ := u.launch f 4
  refine ⟨?_,?_,(Bank.written a).1,(Bank.written c).1,Bank.charged a,Bank.charged c⟩
  · rw [b,request,Arithmetic.request]
  rw [b,d,result,failure]

end Job
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic
