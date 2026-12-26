import Rule30.BobbinLogicTailTrioReader

/-! One computed state and the remaining high digits program an
unbounded output population. Each surviving marker rewrites itself
and adds one label every three sweeps. The repeated output law has
no further data-dependent branch. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control.Population
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends convert realizes)
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def strip := convert (leaving 0) ((entering 0).tail ++ [4]) []

def colony (n t : Nat) : State := ⟨4,rep (rep [1] t ++ [2]) n⟩

theorem beginGrowth (n : Nat) :
    turns (board strip (5*n+3)) 36 = colony n 0 := by
  have a : Sends (entering 0) (rep unit (5*n+3)) (leaving 0) (rep [2] n) := by
    rw [Nat.add_comm,rep.add,rep.mul]
    exact (head 0).join (Scale.copies (body 0) n)
  have z := a.join (realizes (leaving 0) ((entering 0).tail ++ [4]) [] rfl)
  rw [List.append_nil] at z
  have k := Scale.closes (p:=0) (q:=4) (i:=entering 0)
    (a:=(board strip (5*n+3)).ones) (congrArg (List.cons 0) z.1)
  exact k.trans (congrArg (fun s => (⟨4,s⟩ : State)) z.2)

theorem write (n t : Nat) : turns (colony n t) 3=colony n (t+1) := by
  have keep : Sends [4,4,4] [1] [4,4,4] [1] := ⟨rfl,rfl⟩
  have add : Sends [4,4,4] [2] [4,4,4] [1,2] := ⟨rfl,rfl⟩
  have v := Sends.join (Scale.copies keep t) add
  have f : rep [1] t ++ [1,2]=rep [1] (t+1) ++ [2] := by
    rw [rep.add,List.append_assoc]
    rfl
  rw [f] at v
  have h := Scale.copies v n
  have k := Scale.closes (p:=4) (q:=4) (i:=[4,4,4]) (a:=(colony n t).ones) (congrArg (List.cons 4) h.1)
  exact k.trans (congrArg (fun s => (⟨4,s⟩ : State)) h.2)

theorem always (n t : Nat) : turns (colony n 0) (3*t)=colony n t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ,turns.add,ih,write]

theorem size (n t : Nat) : (colony n t).ones.length = (t+1)*n := by
  have a : (rep [1] t).length=t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [rep,List.length_append,ih,show ([1] : Tape).length=1 from rfl]
      omega
  induction n with
  | zero => rfl
  | succ n ih =>
    change (rep (rep [1] t ++ [2]) n).length=_ at ih
    change (rep (rep [1] t ++ [2]) (n+1)).length=_
    rw [rep,List.length_append,List.length_append,ih,a,show ([2] : Tape).length=1 from rfl,
      Nat.mul_succ,Nat.add_comm]

abbrev Plan := Word → Cycler.Twin.Product.Tail.Table

def adjusted (d : Plan) (r : Word) : Cycler.Twin.Product.Tail.Table :=
  fun i => (5*(d r i).1, 5*(d r i).2+3)

def suffix (d : Plan) (r : Word) :=
  Cycler.Twin.Product.Tail.install (adjusted d r) strip

def ticks (d : Plan) (r : Word) (i : Site) :=
  Cycler.Twin.Product.Tail.duration (adjusted d r) i+36

def output (d : Plan) (r : Word) (i : Site) (y : Nat) := (d r i).1*y+(d r i).2

theorem enter (d : Plan) (r : Word) (i : Site) (y : Nat) :
    turns (board (suffix d r) (5*y+digit i)) (ticks d r i) =
      colony (output d r i y) 0 := by
  have a : Cycler.Twin.Product.Tail.image (adjusted d r) i y=5*output d r i y+3 := by
    simp only [Cycler.Twin.Product.Tail.image,adjusted,output,Nat.mul_assoc,
      Nat.mul_add,Nat.add_assoc]
  rw [ticks,turns.add,suffix,Cycler.Twin.Product.Tail.call,a,beginGrowth]

variable {h k : Nat} {p : Table h k} {n x y : Nat} {q r w : Word} {i : Site}

theorem infinite (d : Plan) (g : Runs p n q x r (5*y+digit i) w) :
    let a := launch p n (suffix d) q x
    ∀t, read a (stamp a (elapsed h k n + ticks d r i + 3*t)) =
      colony (output d r i y) t := by
  have e := handoff g (suffix d)
  dsimp only at e ⊢
  rw [Fifo.exact] at e
  intro t
  rw [Fifo.exact,turns.add,turns.add,e,enter,always]

theorem drains (d : Plan) (g : Runs p n q x r (5*y+digit i) w) :
    (∃j,line Bobbin.source (launch p n (suffix d) q x) j=[]) ↔ output d r i y=0 := by
  have a := infinite d g
  dsimp only at a
  rw [Fifo.halt]
  constructor
  · rintro ⟨m,z⟩
    have gone (l : Nat) :
        (turns (scan 0 (launch p n (suffix d) q x)) (m+l)).ones=[] := by
      induction l with
      | zero => exact z
      | succ l ih => rw [Nat.add_succ,turns,turn,ih,send.nil]
    have j := a m
    rw [Fifo.exact] at j
    have t := gone (elapsed h k n + ticks d r i + 2*m)
    rw [show m+(elapsed h k n+ticks d r i+2*m)=elapsed h k n+ticks d r i+3*m by omega,j] at t
    have w := size (output d r i y) m
    rw [t,List.length_nil] at w
    exact (Nat.mul_eq_zero.mp w.symm).resolve_left (Nat.succ_ne_zero _)
  intro z
  have j := a 0
  rw [Fifo.exact,z] at j
  exact ⟨_,congrArg State.ones j⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control.Population
