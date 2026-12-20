import Rule30.BobbinLogicReturnRaceMerge

/-! Two programs choose each other's next instruction on a shared
five-rule orbit. Every transmitted digit is also appended in binary
to the live unary register. The programs below are finite trees. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Merge
set_option Elab.async false

inductive Script where
  | finish (w : Tape)
  | write (digit : Bool) (next : Script)
  | listen (silence event : Script)

def code (b : Bool) : Script → Tape
  | .finish w => w
  | .write a p => if b then right a (code b p) else left a (code b p)
  | .listen p q => branch b (code b p) (code b q)

def start (p : Script) (x : Nat) (q : Script) := bank (code false p) x (code true q)

def number (x : Nat) : List Bool → Nat
  | [] => x
  | a::as => number (2*x+a.toNat) as

/-- Simultaneous writes are outside this protocol. At a listen
instruction a write on the opposite side chooses the second arm. -/
inductive Trace : Script → Script → List Bool → Nat → Tape → Tape → Prop where
  | done (u v : Tape) : Trace (.finish u) (.finish v) [] 0 u v
  | quiet {p q as n u v} (r s : Script) :
      Trace p q as n u v →
      Trace (.listen p r) (.listen q s) as (n+1) u v
  | west {p q as n u v} (a : Bool) (r : Script) :
      Trace p q as n u v →
      Trace (.write a p) (.listen r q) (a::as) (n+1) u v
  | east {p q as n u v} (a : Bool) (r : Script) :
      Trace p q as n u v →
      Trace (.listen r p) (.write a q) (a::as) (n+1) u v

variable {p q : Script} {as : List Bool} {n : Nat} {u v : Tape}

theorem Trace.verified (h : Trace p q as n u v) (x : Nat) :
    turns (start p x q) (29*n)=bank u (number x as) v := by
  induction h generalizing x with
  | done => rfl
  | @quiet p q as n u v r s _ ih =>
    have e : turns (start (.listen p r) x (.listen q s)) 29=start p x q :=
      still x (normal false _ _) (normal true _ _)
    rw [show 29*(n+1)=29+29*n by omega,turns.add,e,ih]
  | @west p q as n u v a r _ ih =>
    have e : turns (start (.write a p) x (.listen r q)) 29=start p (2*x+a.toNat) q :=
      writeLeft x _ a (interrupted true _ _)
    rw [show 29*(n+1)=29+29*n by omega,turns.add,e,ih,number]
  | @east p q as n u v a r _ ih =>
    have e : turns (start (.listen r p) x (.write a q)) 29=start p (2*x+a.toNat) q :=
      writeRight x _ a (interrupted false _ _)
    rw [show 29*(n+1)=29+29*n by omega,turns.add,e,ih,number]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Merge
