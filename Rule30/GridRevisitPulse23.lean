import Rule30.BobbinRelayRailTwentyThree

/-!
A recurrent 23-trit pulse. A short end marker may change during transport,
but its three allowed forms make a closed class. Each 13-ray piece adds
four known trits at the front and preserves the entire count.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

def clock := digits "02002121212121212121212"
def lead := digits "1212"
def stage := digits "12120200212121212121212"
def basic : Nat := 0x1554

def mark : Fin 3 → Trace
  | 0 => digits "102"
  | 1 => digits "121"
  | 2 => digits "212"

def Counts (x : Tape) (n k : Nat) :=
  ∃m, At x n (train clock (mark m) k)

theorem msize (m : Fin 3) : (mark m).length=3 := by
  revert m;decide +kernel

theorem no01 (x : Tape) (n : Nat) :
    ¬ (state x n=cold ∧ state (scan x) n=warm) := by
  cases n with
  | zero => simp [state]
  | succ n =>
    intro h
    have e : scan x n=false := by rw [scan,h.1];rfl
    have u := h.2
    rw [state,e] at u
    cases a : state (scan x) n <;> simp [a, Carry.next] at u

private theorem complete (x : Tape) (n : Nat) :
    ∃ a b c d : Fin 3, (trit a=cold → trit b≠warm) ∧
    trace x n 4=[trit a,trit b,trit c,trit d] := by
  have get (q : Carry) : ∃i,trit i=q := by
    cases q
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨a,ea⟩ := get (state x n)
  obtain ⟨b,eb⟩ := get (state (scan x) n)
  obtain ⟨c,ec⟩ := get (state (scan (scan x)) n)
  obtain ⟨d,ed⟩ := get (state (scan (scan (scan x))) n)
  exact ⟨a,b,c,d,by rw [ea,eb];exact fun l r => no01 x n ⟨l,r⟩,by rw [ea,eb,ec,ed];rfl⟩

private def choose (t : Trace) : Fin 3 :=
  if t=lead++mark 0 then 0 else if t=lead++mark 1 then 1 else 2

private theorem last :
    ∀m a b c d : Fin 3, (trit a=cold → trit b≠warm) →
    let t := walk (mark m++[trit a,trit b,trit c,trit d]) basic.testBit 13
    t=lead++mark (choose t) := by
  decide +kernel

theorem cycle (i : Fin 13) :
    fillTrace clock basic.testBit i.val=basic.testBit i.val := by
  have v : Repeat.manyBits clock basic % 2^13=basic % 2^13 := by decide +kernel
  have e := congrArg (fun z : Nat => z.testBit i.val) v
  simpa only [Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and] using e

variable {x : Tape} {n k : Nat} {m : Fin 3}

theorem transit (h : At x n (train clock (mark m) k))
    (w : Window x n 13 basic.testBit) :
    ∃r, At x (n+13) (lead ++ train clock (mark r) k) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨a,b,c,d,p,q⟩ := complete (passes x 3) n
    have e := last m a b c d p
    rw [Twin.train,At,msize] at h
    have v := w.sweep ((Profile.join x n 3 4).trans (by rw [h,q]))
    refine ⟨choose (walk (mark m++[trit a,trit b,trit c,trit d]) basic.testBit 13),?_⟩
    rw [Twin.train,At,List.length_append,msize]
    exact v.trans e
  | succ k ih =>
    obtain ⟨s,t⟩ := At.take (a:=clock) (b:=train clock (mark m) k) h
    obtain ⟨r,p⟩ := ih t (w.cycle s cycle)
    have u : At x (n+13) stage :=
      (w.sweep s).trans (by decide +kernel : walk clock basic.testBit 13=stage)
    have a : stage++lead=lead++clock := by decide +kernel
    refine ⟨r,?_⟩
    have g := u.extend p
    rw [←List.append_assoc,a,List.append_assoc] at g
    exact g

end Rule30.Grid.Revisit.Pulse23
