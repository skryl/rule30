import Rule30.BobbinLogicReturnCutTable

/-! The first two base-five digits of an unbounded register produce all
25 pairs of entering phases. The quotient contributes zero to each
of the first three phase changes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut.Sensor
open Action (act below rep)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def unit : Tape := [3,2]

def second (a b : Digit) := a+b+(if a.val≥2 then (1:Digit) else 0)
def digit (a q : Digit) := q-a-(if a.val≥2 then (1:Digit) else 0)

theorem decode (a b : Digit) : digit a (second a b)=b := by decide +revert
theorem code (a q : Digit) : second a (digit a q)=q := by decide +revert

def offset (a b : Digit) := 5*b.val+a.val
def width (n : Nat) (a b : Digit) := 25*n+offset a b
def trace (a q : Digit) : Tape := [0,a,q]

def fast : Tape → Tape → Tape
  | _,[] => []
  | w,p::s =>
    let d := Exact.sendFast p w
    d.write::fast d.ones s

theorem fast_eq (w s : Tape) : fast w s = act w s := by
  induction s generalizing w with
  | nil => rfl
  | cons p s ih => rw [fast,act,Exact.sendFast.eq];exact congrArg (List.cons _) (ih _)

theorem free (a q : Digit) :
    act (rep unit 25) (trace a q)=trace a q := by
  rw [←fast_eq]
  decide +revert +kernel

def base (a q : Digit) : Digit :=
  let w := rep unit (offset a (digit a q))
  (fast w (trace a q))[2]!

theorem position (a q : Digit) :
    act (rep unit (offset a (digit a q))) (trace a q)=[a,q,base a q] := by
  rw [←fast_eq]
  decide +revert +kernel

theorem address (n : Nat) (a q : Digit) :
    act (rep unit (width n a (digit a q))) (trace a q)=[a,q,base a q] := by
  have e := (Scale.copies ⟨free a q,(rfl : below (rep unit 25) (trace a q)=_)⟩ n).1
  rw [width,Action.rep.add,Action.rep.mul,Action.append,e,position]

def compiled (f : Table) (N : Nat) := rep unit N ++ program f

theorem route (n : Nat) (a q : Digit) (f : Table) :
    act (compiled f (width n a (digit a q))) (trace a q)=
      [a,q,base a q + complete (f a) q] := by
  rw [compiled,Action.append,address,load]

theorem run (n : Nat) (a q : Digit) (f : Table) :
    (turns ⟨0,compiled f (width n a (digit a q))⟩ 3).write=
      base a q + complete (f a) q := by
  have e := route n a q f
  have r := Scale.closes (p:=0) (i:=trace a q) (a:=compiled f (width n a (digit a q)))
    (q:=base a q+complete (f a) q) (by rw [e];rfl)
  exact congrArg State.write r

theorem firstTwenty (n : Nat) (a q : Digit) (h : q≠4) (f : Table) :
    (turns ⟨0,compiled (fun i j => f i j - base i j) (width n a (digit a q))⟩ 3).write=
      f a q := by
  rw [run,complete,if_neg h]
  exact (show ∀x y : Digit,x+(y-x)=y by decide) _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut.Sensor
