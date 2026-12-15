import Rule30.TwoFeedbackControlSimulation

/-!
The input has two data bits followed by a unary countdown. Everything
left of the independent 102-cell packet depends solely on the schedule,
initial label and countdown. No execution of the register is used to
compile its tape.
-/
namespace Rule30.Two.Feedback.Control
open Recurrent Recurrent.Line Wall

def seed (w : Word) (l : Level) (d : Nat) : Row := fun i =>
  if i<0 then tape w d i else if i<102 then (Recurrent.word (phase l)).testBit i.toNat else false

theorem compiled (w : Word) (l : Level) : Live (seed w l (delay w)) w l (delay w) := by
  refine ⟨⟨fun _ hi => if_pos hi,?_⟩,clears _⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

def input (x : Nat) (l : Level) := low l::high l::List.replicate x true

def args : List Bool → Nat × Level
  | b::c::w => (w.length,pair b c)
  | _ => (0,0)

theorem args_input (x : Nat) (l : Level) : args (input x l)=(x,l) := by
  rw [input,args,List.length_replicate,pair_bits]

namespace Schedule
variable {Q : Type} (p : Schedule Q) (q : Q)

def padding (x : Nat) := delay (p.trace q x)
def extent (x : Nat) := distance (p.trace q x) (p.padding q x)

def row (v : List Bool) :=
  let w := p.trace q (args v).1
  board (seed w (args v).2 (delay w)) w (delay w)

def encoding := patch Parity.period (fun v => -66*↑(p.extent q (args v).1))
  (fun v => 72*p.extent q (args v).1+102) (p.row q)

theorem encoding_row (v : List Bool) : (p.encoding q).row v=p.row q v := by
  apply patched
  · intro i hi
    let w := p.trace q (args v).1
    let k := p.extent q (args v).1
    let j := (-66*(k:Int)-i-1).toNat
    have e : Parity.period.read j=decide (j%2=0) := by
      have p : ∀ n : Fin Parity.period.bits.length,
          Parity.period.bits.get n=decide (n.val=0) := by decide
      exact p ⟨_,Nat.mod_lt j Parity.period.positive⟩
    change i< -66*k at hi
    change Parity.period.read j=seed w (args v).2 (delay w) (i-6*k)
    have u : Pad.Fixed (tape w (delay w)) k := fixed _ _
    rw [e,seed,if_pos (by omega),u _ (by omega),stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    change seed _ _ _ (i-6*↑(p.extent q (args v).1))=false
    rw [seed,if_neg (by omega),if_neg (by omega)]

theorem launch (x : Nat) (l : Level) :
    (p.encoding q).row (input x l)=
      board (seed (p.trace q x) l (p.padding q x)) (p.trace q x) (p.padding q x) := by
  rw [encoding_row,row,args_input]
  rfl

theorem independent (x : Nat) (l j : Level) (i : Int) (h : i<6*↑(p.extent q x)) :
    (p.encoding q).row (input x l) i=(p.encoding q).row (input x j) i := by
  rw [p.launch,p.launch]
  unfold board place
  unfold extent at h
  rw [seed,seed,if_pos (by omega),if_pos (by omega)]

theorem init (x : Nat) (l : Level) :
    p.simulation.Rel (source q x l) ((p.encoding q).row (input x l)) := by
  rw [p.launch]
  exact View.launch (compiled _ _)

theorem correct (x : Nat) (l : Level) :
    Halts (Two.step p.program) (stopped p.program) (source q x l) ↔
      detector.eventually ((p.encoding q).row (input x l)) := p.simulation.correct (p.init q x l)

theorem pulse (x : Nat) (l : Level) (t : Nat) :
    detector.fires (run ((p.encoding q).row (input x l)) t) ↔
      t=13*p.extent q x+4 ∧ p.decideRun q l x=true := by
  rw [p.launch]
  exact p.alarm (compiled _ _) _

theorem classification (x : Nat) (l : Level) :
    Halts (Two.step p.program) (stopped p.program) (source q x l) ↔ p.decideRun q l x=true := by
  rw [p.correct]
  simp only [Detector.eventually,p.pulse,exists_eq_left]

/-- The prefix before the next test, and the label and register
value on arrival. -/
def visit (l : Level) : Nat → Word × Q × Level
  | 0 => ([],q,l)
  | n+1 =>
    let (w,j,k) := visit l n
    (w++p.word j,p.next j,p.transfer j k)

theorem before (x : Nat) (l : Level) (n : Nat) (h : n≤x) :
    let (u,j,k) := p.visit q l n
    p.trace q x=u++p.trace j (x-n) ∧ eval u l=k := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have g := ih (by omega)
    rw [visit]
    cases e : p.visit q l n with
    | mk u jk =>
      rcases jk with ⟨j,k⟩
      rw [e] at g
      obtain ⟨a,b⟩ := g
      refine ⟨?_,?_⟩
      · change _=(u++p.word j)++p.trace _ _
        rw [a,show x-n=x-(n+1)+1 by omega,trace,List.append_assoc]
      change eval (u++p.word j) l=_
      rw [compose,b,word,(compiler (p.valid j)).2.2.2]

/-- A raw zero cell on any lap, including the terminal predicate.
Changing just this cell changes the input of the remaining physical
computation from k to k+2, with exactly the same control tape. -/
theorem any_test (x : Nat) (l : Level) (n : Nat) (h : n≤x) :
    let (u,j,k) := p.visit q l n
    let v := p.trace j (x-n)
    let r := (p.encoding q).row (input x l)
    let d := p.padding q x
    run r (546*u.length+1) (location v d)=decide (k=0) ∧
    (detector.eventually (interrupt r u v d) ↔ p.decideRun j (k+2) (x-n)=true) := by
  have b := p.before q x l n h
  cases e : p.visit q l n with
  | mk u jk =>
    rcases jk with ⟨j,k⟩
    rw [e] at b
    obtain ⟨a,c⟩ := b
    have z : ∀ b : Bool, pair false (!b)=0 ↔ b=true := by decide
    have f := compiled (p.trace q x) l
    rw [p.launch,padding,a]
    rw [a] at f
    have g := f.any_pass (by have := p.length j (x-n);omega) (by rw [p.output,(read_bits _ _).1])
    rw [c,p.output,z] at g
    exact g

end Schedule
end Rule30.Two.Feedback.Control
