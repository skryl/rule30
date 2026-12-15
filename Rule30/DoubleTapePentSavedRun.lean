import Rule30.DoubleTapePentSaved

/-!
Repeated use of both physically written digits. All four choices
at a pair of write sites stay distinguishable at every future read
and every future write, on the original lower tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Saved
open Two.Feedback.Five.Save (Op Bits)
set_option Elab.async false

abbrev Script := Nat → Op
def program (p : Script) : Stream := fun i => loop (p i)
def row (p : Script) (v : Bits) := Stream.input (program p) (phase v)
def eval (p : Script) (i : Nat) (v : Bits) : Nat → Bits
  | 0 => v
  | n+1 => (p (i+n)).next (eval p i v n)

theorem injective (p : Script) (i : Nat) (v w : Bits) (n : Nat) :
    eval p i v n=eval p i w n ↔ v=w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eval,eval,Op.injective,ih]

theorem clock (p : Script) (i : Nat) : Stream.clock (program p) i=7880*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.clock,ih,program,period,Nat.mul_succ]

theorem state (p : Script) (v : Bits) (i : Nat) :
    Stream.state (program p) (phase v) i=phase (eval p 0 v i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.state,ih,program,action,eval,Nat.zero_add]

theorem raw_sample (x : Row) :
    sample x=⟨run x 559 (-258),run x 559 (-253)⟩ := by rw [sample,early];rfl

def Active (p : Script) (i : Nat) (x : Row) (v : Bits) :=
  Stream.Ready (program p) i x (phase v)

variable {p : Script} {i n : Nat} {x : Row} {v : Bits}

theorem Active.ready (h : Active p i x v) :
    Ready x (p i) (Stream.tape (program p) (i+1)) v := by
  have a := Stream.Ready.prepared (p:=program p) (i:=i) (x:=x) (s:=phase v) h
  exact ⟨a,h.2⟩

theorem Active.step (h : Active p i x v) :
    Active p (i+1) (run x 7880) ((p i).next v) := by
  obtain ⟨_,b,c,d⟩ := h.ready.send
  rw [b] at d
  exact ⟨c,d⟩

theorem Active.advance (h : Active p i x v) (n : Nat) :
    Active p (i+n) (run x (7880*n)) (eval p i v n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add,eval,←Nat.add_assoc]
    exact ih.step

theorem start_row (p : Script) (v : Bits) : Active p 0 (row p v) v :=
  Stream.start _ _

theorem execute (p : Script) (v : Bits) (i : Nat) :
    Active p i (run (row p v) (7880*i)) (eval p 0 v i) := by
  simpa only [Nat.zero_add] using (start_row p v).advance i

theorem Active.read (h : Active p i x v) :
    sample x=v ∧ write x=(p i).next (sample x) := by
  obtain ⟨a,b,_⟩ := h.ready.send
  exact ⟨a,by rw [a,b]⟩

theorem reuse (p : Script) (v : Bits) (i : Nat) :
    sample (run (row p v) (7880*(i+1)))=write (run (row p v) (7880*i)) := by
  have h := execute p v i
  rw [Nat.mul_succ,run_add,h.step.read.1,h.ready.send.2.1]

def resumeAt (x : Row) (e f : Bool) (n : Nat) := run (changed x e f) (7163+7880*n)

theorem Active.edited (h : Active p i x v) (e f : Bool) (n : Nat) :
    Active p (i+1+n) (resumeAt x e f n) (eval p (i+1) (observed x e f) n) := by
  have a : Active p (i+1) (run (changed x e f) 7163) (observed x e f) :=
    h.ready.changed e f
  rw [resumeAt,run_add]
  exact a.advance n

theorem Active.target (h : Active p i x v) (b : Bits) :
    ∃ e f, ∀ n, sample (resumeAt x e f n)=eval p (i+1) b n := by
  obtain ⟨e,f,a,_⟩ := h.ready.force b
  exact ⟨e,f,fun n => by rw [←a];exact (h.edited e f n).read.1⟩

theorem edit_eq (u : Op) (v : Bits) (e f g k : Bool) :
    u.write v e f=u.write v g k ↔ e=g ∧ f=k := by
  have a (b c d : Bool) : (b ^^ c)=(b ^^ d) ↔ c=d := by decide +revert +kernel
  simp only [Op.write,Bits.mk.injEq,Op.first,a]
  constructor
  · rintro ⟨r,z⟩
    subst g
    exact ⟨rfl,(a _ _ _).mp z⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem Active.separate (h : Active p i x v) (e f g k : Bool) (n : Nat) :
    (sample (resumeAt x e f n)=sample (resumeAt x g k n) ↔ e=g ∧ f=k) ∧
    (write (resumeAt x e f n)=write (resumeAt x g k n) ↔ e=g ∧ f=k) := by
  obtain ⟨a,b⟩ := (h.edited e f n).read
  obtain ⟨c,d⟩ := (h.edited g k n).read
  rw [b,d,Op.injective,a,c,injective,(h.ready.trace e f).2,(h.ready.trace g k).2,edit_eq]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem physical {r : Nat} (pos : 0<r) (rep : ∀ j, n≤j → p (j+r)=p j)
    (initial : List Bool → Bits) (w : List Bool) :
    (Stream.compile (program p) n r (phase ∘ initial)).row w=row p (initial w) := by
  have a : Stream.Repeats (program p) n r := ⟨pos,fun j l => congrArg loop (rep _ l)⟩
  exact a.built _ w

theorem fits (p : Script) (n : Nat) : Report.fits (program p) n := by
  intro i _
  rw [program,period]
  decide

theorem pulse (p : Script) (n : Nat) (v : Bits) (t : Nat) :
    Report.alarm.fires (run (Report.word (program p) n (phase v)) t) ↔
      t=7880*n+6566 ∧ (eval p 0 v n).value=0 := by
  rw [Report.exact_time (fits p n),Report.time,clock,state,phase_zero]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Saved
