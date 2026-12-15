import Rule30.DoubleLiveTransferTape
import Rule30.TwoMachine

/-!
Transfer X into Y, then transfer Y into X while alternating the
control label. On the even exit halt. On the odd exit keep adding to X.
Every decrement test reads the current row at one site. No intermediate
row is replaced, and a fixed word reports the stop at its exact tick.
-/
namespace Rule30.Two.Transfer
open Double.Live

inductive PC where
  | drain
  | addY
  | back (p : Bool)
  | addX (p : Bool)
  | grow
  | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .drain => .decX .addY (.back false)
  | .addY => .incY .drain
  | .back p => .decY (.addX p) (if p then .grow else .stop)
  | .addX p => .incX (.back (!p))
  | .grow => .incX .grow
  | .stop => .halt

def follow (pc : PC) (v : Bool) : PC × Nat :=
  match pc with
  | .drain => if v then (.back false,130) else (.addY,1)
  | .addY => (.drain,63)
  | .back p => if p ^^ v then (.addX p,1) else (if p then .grow else .stop,57)
  | .addX p => (.back (!p),63)
  | .grow => (.grow,192)
  | .stop => (.stop,0)

/-- The numeral arguments pick out checkpoints in a single unmodified
orbit. The two loops start their test and increment instructions at
distinct offsets 0, 1 and 2, 3 respectively within a command. -/
inductive Rel : Config PC → Row → Prop
  | drain (i j n : Nat) (a : n≤i) :
      Rel ⟨.drain,i-n,j+n⟩ (launch i j n)
  | addY (i j n : Nat) (a : n<i) :
      Rel ⟨.addY,i-n-1,j+n⟩ (run (launch i j n) 1)
  | back (i j k : Nat) (a : k≤i+j) :
      Rel ⟨.back (odd k),k,i+j-k⟩ (run (launch i j (i+2+k)) 2)
  | addX (i j k : Nat) (a : k<i+j) :
      Rel ⟨.addX (odd k),k,i+j-k-1⟩ (run (launch i j (i+2+k)) 3)
  | grow (i j v : Nat) (a : (i+j)%2=1) :
      Rel ⟨.grow,i+j+v,0⟩ (run (launch i j (last i j)) (59+192*v))
  | stop (i j : Nat) (a : (i+j)%2=0) :
      Rel ⟨.stop,i+j,0⟩ (run (launch i j (last i j)) 59)

variable {s : Config PC} {x : Row}

theorem live (h : Rel s x) :
    match s.pc with
    | .drain => x (-121)=decide (s.x=0)
    | .back p => x (-121)=(p ^^ decide (0<s.y))
    | _ => True := by
  cases h with
  | drain i j n a => exact drain_test i j n a
  | back i j k a => exact back_test i j k a
  | _ => trivial

theorem halt_signal (h : Rel s x) : (detector false).fires x ↔ stopped program s := by
  have quiet (i j n t : Nat) (a : n≤last i j) (b : t<59) :
      ¬(detector false).fires (run (launch i j n) t) := by rw [fires];omega
  cases h with
  | drain i j n a =>
    exact iff_of_false (quiet i j n 0 (by unfold last;omega) (by decide)) (by intro h;contradiction)
  | addY i j n a =>
    exact iff_of_false (quiet i j n 1 (by unfold last;omega) (by decide)) (by intro h;contradiction)
  | back i j k a =>
    exact iff_of_false (quiet i j (i+2+k) 2 (by unfold last;omega) (by decide)) (by
      unfold stopped;rw [program];intro h;contradiction)
  | addX i j k a =>
    exact iff_of_false (quiet i j (i+2+k) 3 (by unfold last;omega) (by decide)) (by
      unfold stopped;rw [program];intro h;contradiction)
  | grow i j v a =>
    exact iff_of_false (by rw [fires];omega) (by intro h;contradiction)
  | stop i j a => exact iff_of_true ((fires ..).mpr ⟨rfl,a⟩) rfl

def Next (s : Config PC) (x : Row) (u : PC × Nat) :=
  u.1=(step program s).pc ∧ 0<u.2 ∧
  Rel (step program s) (run x u.2) ∧
  ∀ t<u.2, ¬(detector false).fires (run x t)

private theorem drain_step (i j n : Nat) (a : n≤i) :
    Next ⟨.drain,i-n,j+n⟩ (launch i j n) (follow .drain (launch i j n (-121))) := by
  simp only [drain_test i j n a,Next,step,program]
  by_cases g : n=i
  · subst n
    rw [Nat.sub_self,if_pos rfl]
    refine ⟨rfl,show 0<130 by decide,?_,?_⟩
    · change Rel ⟨.back false,0,j+i⟩ (run (launch i j i) 130)
      rw [launch,← run_add,show 64*i+130=64*(i+2+0)+2 by omega,run_add,
        Nat.add_comm j i]
      exact .back i j 0 (by omega)
    intro t l
    change t<130 at l
    rw [fires,last];omega
  rw [if_neg (by omega : i-n≠0),decide_eq_false (by omega)]
  refine ⟨rfl,show 0<1 by decide,.addY i j n (by omega),?_⟩
  intro t l
  change t<1 at l
  rw [fires,last];omega

private theorem back_step (i j k : Nat) (a : k≤i+j) :
    Next ⟨.back (odd k),k,i+j-k⟩ (run (launch i j (i+2+k)) 2)
      (follow (.back (odd k)) (run (launch i j (i+2+k)) 2 (-121))) := by
  simp only [back_test i j k a,Next,step,program,follow,← Bool.xor_assoc,Bool.xor_self,
    Bool.false_xor]
  have quiet (t : Nat) (l : t<57) :
      ¬(detector false).fires (run (run (launch i j (i+2+k)) 2) t) := by
    rw [← run_add,fires,last];omega
  by_cases g : k=i+j
  · subst k
    rw [Nat.sub_self,if_pos rfl,decide_eq_false (by decide : ¬0<0)]
    refine ⟨rfl,show 0<57 by decide,?_,quiet⟩
    change Rel ⟨if odd (i+j) then .grow else .stop,i+j,0⟩
      (run (run (launch i j (i+2+(i+j))) 2) 57)
    rw [← run_add]
    simp only [odd,decide_eq_true_eq]
    split
    · exact .grow i j 0 ‹_›
    exact .stop i j (by omega)
  rw [if_neg (by omega : i+j-k≠0),decide_eq_true (by omega)]
  refine ⟨rfl,show 0<1 by decide,?_,?_⟩
  · change Rel ⟨.addX (odd k),k,i+j-k-1⟩ (run (run (launch i j (i+2+k)) 2) 1)
    rw [← run_add]
    exact .addX i j k (by omega)
  intro t l
  change t<1 at l
  exact quiet t (by omega)

theorem instruction (h : Rel s x) (g : ¬stopped program s) :
    Next s x (follow s.pc (x (-121))) := by
  cases h with
  | drain i j n a => exact drain_step i j n a
  | back i j k a => exact back_step i j k a
  | addY i j n a =>
    simp only [Next,step,program,follow]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add,launch,← run_add,show 64*n+(1+63)=64*(n+1) by omega,
        Nat.sub_sub,Nat.add_assoc j n]
      exact .drain i j (n+1) a
    intro t l
    rw [← run_add,fires,last];omega
  | addX i j k a =>
    simp only [Next,step,program,follow]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add,launch,← run_add,
        show 64*(i+2+k)+(3+63)=64*(i+2+(k+1))+2 by omega,run_add,Nat.sub_sub,
        ← odd_next]
      exact .back i j (k+1) a
    intro t l
    rw [← run_add,fires,last];omega
  | grow i j v a =>
    simp only [Next,step,program,follow]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add,show 59+192*v+192=59+192*(v+1) by omega,Nat.add_assoc (i+j)]
      exact .grow i j (v+1) a
    intro t _
    rw [← run_add,fires];omega
  | stop i j a => exact False.elim (g rfl)

def simulation : Realizes program (detector false) where
  Rel := Rel
  finish := by
    intro s x h g
    exact ⟨0,(halt_signal h).mpr g⟩
  advance := by
    intro s x h g
    obtain ⟨_,p,r,q⟩ := instruction h g
    exact ⟨_,p,r,q⟩

theorem valid (i j : Nat) : simulation.Rel ⟨.drain,i,j⟩ (encoder.row (input i j)) :=
  Rel.drain i j 0 (Nat.zero_le _)

theorem alarm (i j : Nat) :
    Halts (step program) (stopped program) ⟨.drain,i,j⟩ ↔
      (detector false).eventually (install i j) := simulation.correct (valid i j)

theorem even (i j : Nat) :
    Halts (step program) (stopped program) ⟨.drain,i,j⟩ ↔ (i+j)%2=0 := by
  rw [alarm]
  simp [Detector.eventually,alarm_at]

end Rule30.Two.Transfer
