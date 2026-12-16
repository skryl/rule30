import Rule30.CollisionCutoffPin

/-! Diagnostic input interface. A token stores two ordinary initial
bits a,b and an replacement p for the live value of a.
The trajectory is sampled before any intervention at that tick. -/
namespace Rule30.Collision.Cutoff.Lace
open Packet Ruler Weighted
open Chain (Pair quietTape)
open Route (Tape)
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

structure Token where
  a : Bool
  b : Bool
  p : Bool
deriving Repr

abbrev Feed := List Token
def rawPair (c : Token) : Pair := (c.a,c.b)
def fedPair (c : Token) : Pair := (c.p,c.b)
def initial (w : Feed) := w.map rawPair
def fed (w : Feed) := w.map fedPair
def cost (c : Token) := 2340+60*mismatch (fedPair c)
def delay (w : Feed) := duration 1 (program (fed w))
def shift (j : Int) (c : Token) := j+↑(cost c)-3586
def insert (j : Int) (x : Row) (c : Token) := set (run x 432) (j-220) c.p
def depart (j : Int) (x : Row) (c : Token) := run (insert j x c) (cost c-432)

def trace (j : Int) (x : Row) : Feed → Nat → Row
  | [],t => run x t
  | c::w,t =>
    if t≤432 then run x t
    else if t<cost c then run (insert j x c) (t-432)
    else trace (shift j c) (depart j x c) w (t-cost c)

theorem costBound (c : Token) : 2340≤cost c ∧ cost c≤2400 := by
  have e : mismatch (fedPair c)≤1 := by
    unfold mismatch
    cases (fedPair c).1 ^^ (fedPair c).2 <;> decide
  unfold cost
  omega

theorem delay_cons (c : Token) (w : Feed) : delay (c::w)=cost c+delay w := by
  rw [delay,show program (fed (c::w))=group (fedPair c)++program (fed w) by rfl,
    (join _ _ _).2.1,fedPair,(one c.p c.b).1,(one c.p c.b).2.1]
  rfl

theorem tail (j : Int) (x : Row) (c : Token) (w : Feed) (t : Nat) :
    trace j x (c::w) (cost c+t)=trace (shift j c) (depart j x c) w t := by
  have z := costBound c
  rw [trace,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem after (j : Int) (x : Row) (w : Feed) (t : Nat) :
    trace j x w (delay w+t)=run (trace j x w (delay w)) t := by
  induction w generalizing x j with
  | nil => change run x (0+t)=run (run x 0) t;rw [Nat.zero_add];rfl
  | cons c w ih => rw [delay_cons,Nat.add_assoc,tail,tail,ih]

variable {x : Row} {j : Int} {r : List Pair} {cs : List Op}

theorem staged (c : Token) (h : Tape x j r (group (rawPair c)++cs))
    (o : quietTape r) (g : Has x j 16 (trit.state 1)) :
    Tape (run x 432) (j-220) r (read c.b::final c.b::(fixed++cs)) ∧
      Has (run x 432) (j-220) 16 (trit.state (phase c.a)) := by
  have z := peel [0,front c.a] (read c.b::final c.b::(fixed++cs)) h o g
  rw [(by decide +kernel : ∀a,duration 1 [0,front a]=432),
    (by decide +kernel : ∀a,cells [0,front a]=652),
    (by decide +kernel : ∀a,result 1 [0,front a]=phase a),
    show j+↑(432:Nat)-↑(652:Nat)=j-220 by omega] at z
  exact z

def rest (b : Bool) := final b::fixed
def phase' (p b : Bool) := act (read b) (phase p)

theorem send (c : Token) (h : Tape x j r (group (rawPair c)++cs))
    (o : quietTape r) (g : Has x j 16 (trit.state 1)) :
    Tape (depart j x c) (shift j c) r cs ∧
      Has (depart j x c) (shift j c) 16 (trit.state 1) := by
  obtain ⟨a,b⟩ := staged c h o g
  obtain ⟨m,n⟩ := single c.p a o b
  have z := peel (rest c.b) cs m o n
  have e : 12*units (read c.b) (phase c.p)+duration (phase' c.p c.b) (rest c.b)=cost c-432 := by
    rcases c with ⟨a1,b1,p⟩
    cases b1 <;> cases p <;> rfl
  have u : width (read c.b)+cells (rest c.b)=2934 :=
    (by decide +kernel : ∀b,width (read b)+cells (rest b)=2934) _
  have q : result (phase' c.p c.b) (rest c.b)=1 :=
    (by decide +kernel : ∀p b,result (phase' p b) (rest b)=1) _ _
  have f := costBound c
  have d : j-220+↑(12*units (read c.b) (phase c.p))-↑(width (read c.b))+
      ↑(duration (phase' c.p c.b) (rest c.b))-↑(cells (rest c.b))=shift j c := by
    unfold shift
    omega
  unfold phase' at e q d
  rw [←run_add,e,q,d] at z
  exact z

theorem sendAll (w : Feed) (h : Tape x j r (program (initial w)))
    (o : quietTape r) (g : Has x j 16 (trit.state 1)) :
    let y := trace j x w (delay w)
    let k := j+↑(delay w)-3586*↑w.length
    Chain.Tape y k r ∧ alarm y k := by
  induction w generalizing j x with
  | nil =>
    dsimp only
    rw [List.length_nil,show delay []=0 by rfl,trace,run,show j+↑(0:Nat)-3586*↑(0:Nat)=j by omega]
    exact ⟨h,g⟩
  | cons c w ih =>
    obtain ⟨a,b⟩ := send (cs:=program (initial w)) c h o g
    dsimp only
    rw [delay_cons,tail,List.length_cons,
      show j+↑(cost c+delay w)-3586*↑(w.length+1)=shift j c+↑(delay w)-3586*↑w.length by
        unfold shift;omega]
    exact ih a b

end Rule30.Collision.Cutoff.Lace
