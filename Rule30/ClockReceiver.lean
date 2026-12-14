import Rule30.QuietCountdown

/-!
A fixed-tail receiver for a variable-duration weighted trit program.
The initial material on the left depends only on the schedule.
-/
namespace Rule30.ClockLatch
open Packet CountRail
open Weighted (Op Q cells)
open Countdown (Loaded edge tick)
open TritLatch (linker stateBit extent)

def Tailed (v : Preload.Bits) (m : Nat) :=
  ∀ j : Nat, v (m+j)=Latched.col (296+j) 0

private theorem restored (g : Nat) (v : Preload.Bits) (j : Nat) :
    (Preload.restore g v (j+1),Preload.restore g v j)=
      Latched.pairs v (g.testBit 0,g.testBit 1) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Latched.pairs,←ih]
    rfl

private theorem Tailed.pre {v : Preload.Bits} {m : Nat} (h : Tailed v m) (g : Nat) :
    Tailed (Preload.pre g v) (m+143) := by
  intro j
  have p := Latched.track v (g.testBit 0,g.testBit 1) _ h j
  rw [←restored] at p
  rw [Preload.pre,show m+143+j+2=m+144+j+1 by omega]
  exact congrArg Prod.fst p

private theorem Tailed.rewind {v : Preload.Bits} {m : Nat} (h : Tailed v m) (g t : Nat) :
    Tailed (Preload.rewind g t v) (m+143*t) := by
  induction t generalizing m v with
  | zero => exact h
  | succ t ih =>
    rw [Preload.rewind,show m+143*(t+1)=m+143+143*t by omega]
    exact ih (h.pre _)

theorem Tailed.plan {v : Preload.Bits} {m : Nat} (h : Tailed v m) (k : Nat) :
    Tailed (Preload.plan k v) (m+143*(12*k)) := by
  induction k generalizing m v with
  | zero => exact h
  | succ k ih =>
    rw [Preload.plan,show m+143*(12*(k+1))=m+143*12+143*(12*k) by omega]
    exact ih (h.rewind _ _)

def tape (n : Nat) := Preload.plan (32*n+3) (Latched.tape linker)

theorem outside (n i : Nat) :
    tape n (extent (tick n)+i)=Latched.col (296+i) 0 := by
  have a : Tailed (Latched.tape linker) (Latched.span linker) := Latched.background _
  have e := a.plan (32*n+3) i
  rw [show 12*(32*n+3)=tick n by unfold tick;omega] at e
  exact e

def start (n : Nat) : Int := 1-↑(tick n)
def left (n : Nat) : Row := fun i => tape n (start n-1-i).toNat

def row (n : Nat) (q : Q) (u : List Op) :=
  Countdown.encoded (start n) (left n) q u

variable {x : Row} {q : Q} {u : List Op} {n t : Nat}

theorem prepared (n : Nat) (q : Q) (u : List Op) :
    Loaded (row n q u) (1-↑(tick n)) q u := Countdown.init _ _ _ _

theorem controller (hq : Square.finish u q=2)
    (gap : beats u q=32*n ∨ 32*n+3≤beats u q) :
    Latched.Program (run (row n q u) (tick n)) linker := by
  intro i
  have h := prepared n q u
  have ready : Preload.Before (row n q u) (start n) (i+1) (tape n) := by
    intro j hj
    rw [row,(Countdown.exterior _ _ _ _).1 _ (by omega),
      left,show (start n-1-(start n-1-↑j)).toNat=j by omega]
  have g : Preload.Scheduled (row n q u) (start n) (32*n+3) :=
    phase_tail h hq gap
  have e := ready.execute g i (by omega)
  rw [show edge (start n) (32*n+3)=1 by unfold edge start tick;omega,
    show 12*(32*n+3)=tick n by unfold tick;omega,show (1:Int)-1-↑i= -↑i by omega] at e
  exact e

def result (n : Nat) (q : Q) (u : List Op) := decide (beats u q≠32*n)

theorem answer (h : Loaded x (1-↑(tick n)) q u) (hq : Square.finish u q=2)
    (gap : beats u q=32*n ∨ 32*n+3≤beats u q) :
    Has (run x (tick n)) 1 16 (trit.state (stateBit (result n q u))) := by
  have eq : edge (1-↑(tick n)) (32*n+3)=1 := by unfold edge tick;omega
  rw [show tick n=12*(32*n+3) by unfold tick;omega]
  rcases gap with before | after
  · have v := h.final hq n before
    rw [eq] at v
    rw [result,decide_eq_false (by omega)]
    exact v
  have v := h.trace (32*n+3) after
  rw [eq,Countdown.cycle] at v
  rw [result,decide_eq_true (by omega)]
  exact v.replace (by decide) Countdown.slow

theorem silent (s : Space u) (hq : Square.finish u q=2)
    (gap : beats u q=32*n ∨ 32*n+3≤beats u q) (ht : t<tick n) :
    ¬Flag (run (row n q u) t) (-6) := by
  by_cases long : t+3≤tick n
  · exact quiet_until (prepared n q u) s hq gap long
  have p := controller hq gap
  by_cases last : t+1=tick n
  · exact final (by rw [←run_add,last];exact p)
  exact penultimate (by rw [←run_add,show t+2=tick n by omega];exact p)

theorem reports (s : Space u) (hq : Square.finish u q=2)
    (gap : beats u q=32*n ∨ 32*n+3≤beats u q) (a : Bool) (t : Nat) :
    (alarm a).fires (run (row n q u) t) ↔
      tick n+21≤t ∧ (t-(tick n+21))%17=0 ∧ result n q u=a := by
  by_cases ht : t<tick n
  · simp [alarm_iff,silent s hq gap ht,show ¬tick n+21≤t by omega]
  have u := readout (controller hq gap) (answer (prepared _ _ _) hq gap) a (t-tick n)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt ht),Nat.sub_sub,
    show 21≤t-tick n ↔ tick n+21≤t by omega] at u
  exact u

structure Job where
  slot : Nat
  register : Q
  tape : List Op

def Job.origin (c : Job) := start c.slot-↑(extent (tick c.slot))
def Job.seed (c : Job) := row c.slot c.register c.tape
def Job.len (c : Job) := extent (tick c.slot)+83+cells c.tape

def encoding (load : List Bool → Job) : Encoding where
  left := Latched.encode.left
  right := ⟨[false],by decide⟩
  start w := (load w).origin
  data w :=
    let c := load w
    List.ofFn fun i : Fin c.len => c.seed (c.origin+i.val)

theorem seed_eq (load : List Bool → Job) (w : List Bool) :
    (encoding load).row w=(load w).seed := by
  funext i
  let c := load w
  have ⟨l,r⟩ := Countdown.exterior (start c.slot) (left c.slot) c.register c.tape
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · rename_i h
    rw [Latched.left_at,←outside c.slot]
    change _=Countdown.encoded _ _ _ _ i
    change i<c.origin at h
    rw [l _ (by unfold Job.origin at h;omega),left]
    unfold Job.origin at h
    change tape c.slot (extent (tick c.slot)+(c.origin-i-1).toNat)=_
    unfold Job.origin
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rename_i h
  have e : start c.slot+83+↑(cells c.tape)≤i := by
    change ¬(i-c.origin).toNat<c.len at h
    unfold Job.origin Job.len at h
    omega
  exact (show _=false by simp [Period.read]).trans (r i e).symm

end Rule30.ClockLatch
