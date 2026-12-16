import Rule30.CompassQueueFlareMillGate

/-!
Two fixed taps of the source queue supply two different cells.
The first operand uses active-low polarity. Editing the XNOR
at tick two exchanges entire future spacetime diagrams.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Gate
open Two (ends endpoints)
open Packet (Has evolve)
set_option Elab.async false

def board (n : Nat) (a b : Bool) : Row := fun j =>
  if j<site n+6 then bit (47+(j-site n))
  else (value a b).testBit (j-(site n+6)).toNat

def left (w : Word) := (w[4]?).getD false
def right (w : Word) := (w[w.length-5]?).getD false

def west : Period where
  bits := List.ofFn fun i : Fin 143 => bit (52-↑i.val)
  positive := by rw [List.length_ofFn];decide

def code (n : Nat) : Encoding where
  left := west
  right := ⟨[false],by decide⟩
  start _ := site n+6
  data w := List.ofFn fun i : Fin 20 => (value (left w) (right w)).testBit i.val

def edit (x : Row) (n : Nat) := Copy.flip (run x 2) (result n)
def seen (x : Row) (n : Nat) := splice (trace x 2) (trace (edit x n) 2) 2

variable {n m t : Nat} {a b : Bool} {x y : Row} {j s : Int}

theorem bound (a b : Bool) : value a b<2^20 := by cases a <;> cases b <;> decide
theorem outside (a b : Bool) (u : 20≤t) : (value a b).testBit t=false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound a b) (Nat.pow_le_pow_right (by decide) u))

theorem taps (m : Nat) (a b : Bool) :
    left (endpoints m a b)=a ∧ right (endpoints m a b)=b := by
  refine ⟨rfl,?_⟩
  simp only [right,endpoints,List.length_append,List.length_cons,
    show suffix.length=4 from rfl,copiesLength]
  rw [List.getElem?_append_right (by change 4≤_;omega),
    List.getElem?_append_right (by simp [suffix];omega),List.getElem?_append_right (by simp [copiesLength,suffix];omega)]
  simp only [List.length_cons,show suffix.length=4 from rfl,copiesLength]
  rw [show 4+(4+1+(5*(m+1)+(4+1)))-5-4-(4+1)-5*(m+1)=0 by omega]
  rfl

theorem extent (n : Nat) (w : Word) :
    (code n).left.bits.length=143 ∧ (code n).right.bits.length=1 ∧
    (code n).start w=site n+6 ∧ ((code n).data w).length=20 := by
  simp only [code,west,List.length_ofFn];exact ⟨trivial,rfl,trivial,trivial⟩

theorem encoded (n m : Nat) (a b : Bool) :
    (code n).row (endpoints m a b)=board n a b := by
  funext j
  rw [Encoding.row,board]
  dsimp only [code]
  split
  · simp only [west,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,(taps m a b).1,(taps m a b).2]
  rename_i g
  rw [List.length_ofFn] at g
  simp [Period.read,outside a b (show 20≤(j-(site n+6)).toNat by omega)]

theorem fits (n : Nat) (a b : Bool) : Fits (board n a b) n a b := by
  constructor
  · intro j l;rw [board,if_pos l];congr 1;omega
  intro j l
  rw [board,if_neg (by omega),show (site n+6+↑j-(site n+6)).toNat=j by omega]

theorem independent (n : Nat) (a b : Bool) :
    board n (!a) b=Copy.flip (board n a b) (site n+9) ∧
    board n a (!b)=Copy.flip (board n a b) (site n+13) := by
  have table : ∀ a b : Bool,∀ i : Fin 20,
     ((value (!a) b).testBit i.val =
       if i.val=3 then !(value a b).testBit i.val else (value a b).testBit i.val) ∧
     ((value a (!b)).testBit i.val =
       if i.val=7 then !(value a b).testBit i.val else (value a b).testBit i.val) := by
    decide +kernel
  apply And.intro <;> funext j <;> unfold Copy.flip board
  all_goals
    by_cases u : j<site n+6
    · simp only [if_pos u,if_neg (show j≠site n+9 by omega),if_neg (show j≠site n+13 by omega)]
    by_cases l : j<site n+26
    · let i : Fin 20 := ⟨(j-(site n+6)).toNat,by omega⟩
      simp only [if_neg u,show j=site n+9 ↔ i.val=3 by unfold i;dsimp;omega,
        show j=site n+13 ↔ i.val=7 by unfold i;dsimp;omega]
      first | exact (table a b i).1 | exact (table a b i).2
    simp only [if_neg u,if_neg (show j≠site n+9 by omega),if_neg (show j≠site n+13 by omega),
      outside _ _ (show 20≤(j-(site n+6)).toNat by omega)]

theorem cone (e : y=Copy.flip x s) (l : j<s-↑t ∨ s+↑t<j) :
    run y t j=run x t j := by
  induction t generalizing j with
  | zero => rw [run,run,e,Copy.flip,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (j:=j-1) (by omega),ih (j:=j) (by omega),
      ih (j:=j+1) (by omega)]

theorem exchanged (n : Nat) (a b : Bool) : edit (board n a b) n=run (board n (!a) b) 2 := by
  have table : ∀ a b : Bool,∀ i : Fin 5,
      ((evolve (packed (!a) b) 2).testBit (27+i.val))=
        if i.val=4 then !(evolve (packed a b) 2).testBit (27+i.val)
        else (evolve (packed a b) 2).testBit (27+i.val) := by decide +kernel
  funext j
  rw [edit,Copy.flip]
  by_cases u : j<site n+7 ∨ site n+11<j
  · rw [if_neg (by unfold result;omega)]
    exact (cone (independent n a b).1 (by omega)).symm
  let i : Fin 5 := ⟨(j-(site n+7)).toNat,by omega⟩
  have atJ (a : Bool) := ((fits n a b).packet.after 2 (m:=44) (by decide))
    (27+i.val) (by omega)
  have f := atJ a
  have g := atJ (!a)
  have d : site n-22+↑(2:Nat)+↑(27+i.val:Nat)=j := by unfold i;dsimp;omega
  rw [d] at f g
  simp only [←f,←g,show j=result n ↔ i.val=4 by unfold result i;dsimp;omega]
  exact (table a b i).symm

theorem continuation (n : Nat) (a b : Bool) (t : Nat) :
    run (edit (board n a b) n) t=run (board n (!a) b) (2+t) := by
  rw [exchanged,run_add]

theorem full (n : Nat) (a b : Bool) : seen (board n a b) n=trace (board n (!a) b) 2 := by
  funext t
  rw [seen,splice,trace,trace,trace]
  split
  · exact (cone (independent n a b).1 (by unfold site;omega)).symm
  rw [continuation,Nat.add_sub_of_le (by omega)]

theorem correct (n m : Nat) (r : m%5=0 ∨ m%5=1) (a b : Bool) :
    let x := (code n).row (endpoints m a b)
    run x 2 (result n)=(!(a ^^ b)) ∧
    ((∃ t,double (trace x 2) t) ↔ ends (endpoints m a b)) ∧
    (ends (endpoints m a b) → First (double (trace x 2)) (date n)) ∧
    (¬ends (endpoints m a b) → ∀ t,run x t 2=Column.Heartbeat.high n t) := by
  dsimp only
  rw [encoded,Two.xor m r]
  have h := fits n a b
  refine ⟨h.raw,h.truth,h.pair,fun e => ?_⟩
  rw [show a=b by simpa using e]
  exact (fits n b b).unchanged

theorem causal (n m : Nat) (r : m%5=0 ∨ m%5=1) (a b : Bool) :
    let x := (code n).row (endpoints m a b)
    let y := (code n).row (endpoints m (!a) b)
    (∀ t,run (edit x n) t=run y (2+t)) ∧ seen x n=trace y 2 ∧
    ((∃ t,double (seen x n) t) ↔ ¬ends (endpoints m a b)) ∧
    (¬ends (endpoints m a b) → First (double (seen x n)) (date n)) := by
  dsimp only
  rw [encoded,encoded,full,Two.xor m r,(fits n (!a) b).truth]
  have u : (!a)≠b ↔ ¬a≠b := by cases a <;> cases b <;> decide
  exact ⟨continuation n a b,rfl,u,fun e => (fits n (!a) b).pair (u.mpr e)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Gate
