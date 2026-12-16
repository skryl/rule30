import Rule30.ForwardLoomBobbinScale

/-! Four-phase self-replication. The auxiliary queue consumes one
residue and adds all its descendants through the given phase history.
Its phase vector moves to the next column at the same time. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clone
open Action (act below rep)
set_option Elab.async false

abbrev Node := Tape × Tape

def arc : Tape → Tape → Node
  | [],u => ([],u)
  | p::s,u =>
    let t := Exact.sendFast p u
    let z := arc s t.ones
    (t.write::z.1,z.2)

def step : Node → Node
  | (s,[]) => (s,[])
  | (s,r::w) =>
    let z := arc s [r]
    (z.1,w++z.2)

def run (x : Node) : Nat → Node
  | 0 => x
  | n+1 => step (run x n)

theorem arc_eq (s u : Tape) : arc s u=(act u s,below u s) := by
  induction s generalizing u with
  | nil => rfl
  | cons p s ih => rw [arc,Exact.sendFast.eq,ih,Action.act,below]

theorem step_eq (s : Tape) (r : Digit) (w : Tape) :
    step (s,r::w)=(act [r] s,w++below [r] s) := by
  rw [step,arc_eq]

theorem run_add (x : Node) (n m : Nat) : run x (n+m)=run (run x n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,run,ih,run]

theorem empty (s : Tape) : below [] s=[] := by
  induction s with
  | nil => rfl
  | cons p s ih => exact ih

theorem eaten (s w v : Tape) :
    run (s,w++v) w.length=(act w s,v++below w s) := by
  induction w generalizing s v with
  | nil => rw [Action.none,empty,List.append_nil];rfl
  | cons r w ih =>
    rw [List.length_cons,Nat.add_comm,run_add,List.cons_append,
      show run (s,r::(w++v)) 1=step (s,r::(w++v)) from rfl,step_eq,
      List.append_assoc,ih,
      show r::w=[r]++w from rfl,Action.append,below.product,List.append_assoc]

structure Meter where
  fast : Bool
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def fee (m : Meter) (r : Digit) : Nat :=
  match r.val with
  | 0 => m.a
  | 1 => m.b
  | 2 => m.c
  | 3 => 0
  | _ => m.d

def mass (m : Meter) : Tape → Nat
  | [] => 0
  | r::w => fee m r+mass m w

def rate (m : Meter) (x y : Nat) : Bool :=
  if m.fast then decide (2*x<y ∧ y<3*x) else decide (y<2*x)

def enabled (m : Meter) (w : Tape) := w.all (fun r=>decide (0<fee m r))

def certificate (m : Meter) (s : Tape) :=
  ([0,1,2,3,4] : Tape).all (fun r =>
    if fee m r=0 then true else
    let z := arc s [r]
    z.1 == s && enabled m z.2 && rate m (fee m r) (mass m z.2))

def Ready (v : Node) := ∃m, certificate m v.1=true ∧ enabled m v.2=true

def Reaches (v : Node) := ∃n, Ready (run v n)

end Rule30.ForwardLoom.Bobbin.Fifo.Clone
