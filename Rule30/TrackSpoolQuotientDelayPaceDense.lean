import Rule30.TrackSpoolQuotientDelayPaceHalf
import Rule30.TrackSpoolQuotientDelayOrderDecode

/-!
A dense input for the phase-68 divider. Each independent bit b encodes
the pair b,!b of a cyclic tag source with successive appendants 1,0.
Only one physical data slot per pair is installed. The first sweep
therefore generates an arbitrary mixed word, with no holes. The next
pulse carries the entire tail, while a single cell exposes the head.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Dense
open Order (Word binary bits)
open LampStop.Octave.Half (Front)

def program : CTS.Program :=
  ⟨2,by decide,fun i => [decide (i.val=0)]⟩

def start : Fin program.size := ⟨0,by decide⟩
def second : Fin program.size := ⟨1,by decide⟩

def pairs : Word → Word
  | [] => []
  | b::w => b::(!b)::pairs w

def load (s : Nat) : Word → Code
  | [] => []
  | b::w => (s,!b)::load (s*2) w

def weights (s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => s::weights (s*2) n

def data (w : Word) := load 1 w
def board (x : Row) (j : Int) (w : Word) := Halve.board x j (data w)
def baseline (n : Nat) := age (data (List.replicate n false))
def date (n value : Nat) := 146+68*(baseline (n+1)+value)
def point (j : Int) (n value : Nat) := j-156+↑(date n value)

theorem sweep (w : Word) :
    Tag.state program start (pairs w)=CTS.initial program w := by
  have e := Tag.sweep (p:=program) start (pairs w) []
  rw [List.append_nil,List.nil_append] at e
  have q : Tag.rotate (p:=program) start (pairs w).length=start ∧
      Tag.writes program start (pairs w)=w := by
    clear e
    induction w with
    | nil => exact ⟨rfl,rfl⟩
    | cons b w ih =>
      have f : Tag.next (p:=program) (Tag.next (p:=program) start)=start := rfl
      simp only [pairs,List.length_cons,Tag.rotate,Tag.writes,f,ih.1,ih.2]
      cases b <;> exact ⟨trivial,rfl⟩
  rw [Tag.state,e,q.1,q.2]
  rfl

theorem size (s : Nat) (w : Word) :
    (load s w).map Prod.fst=weights s w.length ∧
    (load s w).map Prod.snd=w.map Bool.not ∧
    bound (load s w)+s=s*2^w.length ∧
    Halve.value (load s w)=s*binary w := by
  induction w generalizing s with
  | nil => simp [load,weights,bound,Halve.value,sum,Order.binary]
  | cons b w ih =>
    obtain ⟨a,d,e,f⟩ := ih (s*2)
    have l := fit (load (s*2) w)
    unfold Halve.value at f ⊢
    simp only [load,List.map_cons,List.length_cons,weights,a,d,bound,sum,Order.binary,
      Nat.pow_succ',←Nat.mul_assoc,Nat.mul_add]
    cases b <;> simp <;> omega

theorem independent (w : Word) :
    (data w).map Prod.fst=weights 1 w.length ∧ (data w).map Prod.snd=w.map Bool.not ∧
    age (data w)=baseline w.length ∧ Halve.value (data w)=binary w := by
  obtain ⟨a,d,e,f⟩ := size 1 w
  have eq (v : Word) : (data v).length=v.length := by
    simpa [data] using congrArg List.length (size 1 v).2.1
  let v := List.replicate w.length false
  have g := (size 1 v).2.2.1
  have m : v.length=w.length := List.length_replicate
  rw [m] at g
  have y : bound (data w)=bound (data v) := by unfold data;omega
  have r : base (data w)=base (data v) := by rw [base,base,eq,eq,m,y]
  have c : padding (data w)=padding (data v) := by rw [padding,padding,r]
  refine ⟨a,d,?_,by simpa [data] using f⟩
  change age (data w)=age (data v)
  rw [age,age,base,base,(Pace.size _).1,(Pace.size _).2.2,(Pace.size _).1,
    (Pace.size _).2.2,eq,eq,m,y,c]

theorem time (b : Bool) (w : Word) :
    Halve.time (data (b::w))=date w.length (binary w) := by
  obtain ⟨_,_,e,f⟩ := independent (b::w)
  rw [Halve.time,e,f,List.length_cons,Order.binary,date]
  cases b <;> simp <;> omega

theorem pulse (x : Row) (j : Int) (b : Bool) (w : Word) :
    Front (board x j (b::w)) (j-164) (date w.length (binary w)) b := by
  have e := Halve.quotient x j (data (b::w))
  rw [time,(independent _).2.2.2,Order.binary,LampStop.Octave.Half.parity,
    show (b.toNat+2*binary w)%2=b.toNat by cases b <;> simp <;> omega,
    show decide (b.toNat=1)=b by cases b <;> decide] at e
  exact e

theorem raw (x : Row) (j : Int) (b : Bool) (w : Word) :
    run (board x j (b::w)) (date w.length (binary w)) (point j w.length (binary w))=b := by
  rw [point,show j-156=j-164+8 by omega]
  exact LampStop.Octave.Half.raw (pulse x j b w)

theorem source (x : Row) (j : Int) (b : Bool) (w : Word) :
    let c := Tag.state program start (pairs (b::w))
    let t := date w.length (binary w)
    let u := run (board x j (b::w)) t (j-156+↑t)
    let r := bits w.length ((t-146)/68-baseline (w.length+1))
    c.tape=u::r ∧ (CTS.next c).phase=second ∧
    (CTS.next c).tape=r++(if u then [true] else []) := by
  dsimp only
  have e : bits w.length (binary w)=w := by simpa using Order.low w []
  rw [sweep,←point,raw,
    show (date w.length (binary w)-146)/68-baseline (w.length+1)=binary w by unfold date;omega,e]
  cases b <;> simp [CTS.initial,CTS.next,program,second]

end Rule30.TrackSpool.Quotient.Delay.Pace.Dense
