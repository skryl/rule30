import Rule30.DoubleTapePentRadixRegisterStore
import Rule30.DoubleTapePentRadixFifoTag
import Rule30.DoubleTapePentPeriod

/-!
Insert n complete returns between successive tag steps. During
each delay all four possible input pairs remain distinguishable,
and the extra 00 code prevents premature zero reports.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register.Delay
set_option Elab.async false

def block (n i : Nat) := (n+1)*i
def program (p : Cycle) (n : Nat) : Program := fun j =>
  if j%(n+1)=n then tag (p.rulesAt (j/(n+1))) else hold
def clock (n i : Nat) := 6566*(block n i+n)+6069
def encode (p : Cycle) (n : Nat) :=
  Stream.compile (script (program p n)) 0 (block n p.size) Cycle.initial
def start (p : Cycle) (n : Nat) (q : Block) := (encode p n).row q.bits
def trial (p : Cycle) (n : Nat) (q : Block) (e : Changes) (i : Nat) :=
  state (program p n) q.phase e (block n i)
def alarm (p : Cycle) (n : Nat) (q : Block) (e : Changes) (t : Nat) :=
  FiveRead.complete 0 (FiveRead.read (orbit (program p n) q.phase e)) t

variable {p : Cycle} {n i j k : Nat} {q : Block} {e : Changes}

theorem succ (n i : Nat) : block n (i+1)=block n i+n+1 := by
  unfold block;rw [Nat.mul_succ];omega

theorem index (i : Nat) (h : k≤n) :
    (block n i+k)%(n+1)=k ∧ (block n i+k)/(n+1)=i := by
  rw [block,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (by omega),Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem holds (p : Cycle) (n i k : Nat) (l : k<n) : program p n (block n i+k)=hold := by
  rw [program,(index i (by omega : k≤n)).1,if_neg (by omega)]

theorem tag_at (p : Cycle) (n i : Nat) : program p n (block n i+n)=tag (p.rulesAt i) := by
  have z := index i (Nat.le_refl n)
  rw [program,z.1,z.2,if_pos rfl]

theorem repeats (p : Cycle) (n : Nat) :
    Stream.Repeats (script (program p n)) 0 (block n p.size) := by
  refine ⟨Nat.mul_pos (by omega) p.positive,?_⟩
  intro i _
  have z : p.index (i/(n+1)+p.size)=p.index (i/(n+1)) := Fin.ext (Nat.add_mod_right _ _)
  rw [script,script,program,program,block,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by omega),Cycle.rulesAt,Cycle.rulesAt,z]

theorem built (p : Cycle) (n : Nat) (q : Block) :
    start p n q=seed (program p n) q.phase := by
  rw [start,encode,(repeats p n).built]
  cases q <;> rfl

theorem budget (p : Cycle) (n : Nat) (q : Block) :
    let t := 6566*block n p.size
    ((encode p n).data q.bits).length+(encode p n).left.bits.length≤46+t+2^(2*t) := by
  have h := Stream.budget (script (program p n)) 0 (block n p.size) Cycle.initial q.bits
  dsimp only at h
  rw [(regular _).clock,Nat.zero_add,show Flash.period 10=6566 by rfl,
    show 2+6566*block n p.size+44=46+6566*block n p.size by omega] at h
  exact h

theorem advance (p : Cycle) (q : Block) (i : Nat)
    (h : ∀ k<n,e (block n i+k+1)=(false,false)) :
    trial p n q e (i+1)=
      result (tag (p.rulesAt i)) (serial (program p n) q.phase e (block n i)) := by
  rw [trial,succ,state,tag_at]
  exact congrArg _ (retain _ _ _ _ _ (holds p n i) h)

theorem unchanged (p : Cycle) (n : Nat) (q : Block) (i : Nat) :
    trial p n q quiet i=(p.queue q i).phase := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [advance p q i (fun _ _ => rfl),raw,stored]
    rw [trial] at ih
    rw [ih,appendant,Cycle.queue]

theorem schedule (p : Cycle) (n : Nat) (q : Block) (e : Changes) (t : Nat) :
    alarm p n q e t ↔ ∃ i,t=clock n i ∧ trial p n q e (i+1)=0 := by
  rw [alarm,detected]
  constructor
  · rintro ⟨j,d,u⟩
    let i := j/(n+1)
    let k := j%(n+1)
    have l : k≤n := by have := Nat.mod_lt j (by omega : 0<n+1);unfold k;omega
    have w : j=block n i+k := (Nat.div_add_mod j (n+1)).symm
    rw [w] at d u
    by_cases a : k=n
    · rw [a] at d u
      exact ⟨i,d,by rw [trial,succ];exact u⟩
    rw [holds p n i k (by omega),(held _).1] at u
    exact absurd u (held _).2.2
  rintro ⟨i,d,u⟩
  rw [trial,succ] at u
  exact ⟨block n i+n,d,u⟩

theorem report (p : Cycle) (n : Nat) (q : Block) (t : Nat) :
    FiveRead.complete 0 (FiveRead.read (run (start p n q))) t ↔
      ∃ i,t=clock n i ∧ CTS.halted (p.source q (i+1)) := by
  have g := schedule p n q quiet t
  rw [alarm,show orbit (program p n) q.phase quiet=run (start p n q) by
    rw [built];exact funext (unedited _ _)] at g
  simpa only [unchanged,Block.active,CTS.halted,(p.aligned q _).1] using g

theorem halts (p : Cycle) (n : Nat) (q : Block) :
    Halts CTS.next CTS.halted (CTS.initial p.program q.bits) ↔
      ∃ t,FiveRead.complete 0 (FiveRead.read (run (start p n q))) t := by
  constructor
  · rintro ⟨i,h⟩
    cases i with
    | zero =>
      change q.bits=[] at h
      cases q
      · exact ⟨_,(report _ _ _ _).mpr ⟨0,rfl,rfl⟩⟩
      all_goals cases h
    | succ i => exact ⟨_,(report _ _ _ _).mpr ⟨i,rfl,h⟩⟩
  rintro ⟨t,a⟩
  obtain ⟨i,_,h⟩ := (report p n q t).mp a
  exact ⟨i+1,h⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register.Delay
