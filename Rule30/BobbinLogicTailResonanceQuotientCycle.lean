import Rule30.BobbinLogicTailResonanceQuotientRun
import Rule30.BobbinLogicReturnRebaseScale
import Rule30.BobbinLogicTailTrioBranch

/-! Move the rear timer to the controller and restore the unit count.
A site is consumed on each call. The reduction can be iterated with
an ordinary finite tree of sites, or under a separate closure proof. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient
open Action (rep)
open Drift (Sends convert realizes)
open Mirror.Latch (writeState state)
open Subst
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def entry (p : Digit) (t : Tape) (n : Nat) := State.mk p (t++rep unit n)
def site (p : Digit) (g : Bool → Tape) :=
  writeState p ⟨4,rear⟩++(Ramp.block (program g)++front)

theorem start (n : Nat) (b : Bool) (p : Digit) (g : Bool → Tape) :
    turns (entry p (site p g) (count n b)) (duration b) =
      ⟨terminal b,g b++Memory.data n⟩ := by
  have a := Ramp.fire (b:=b) (k:=Ramp.label b) (by cases b <;> rfl) (program g)
  change Sends (Launch.pulses b) _ (Launch.pulses b) _ at a
  have e := (a.join (enter b)).join (divide n b)
  have h := Rebase.shift (q:=Memory.cursor b) (state p ⟨4,rear⟩) e (leave b)
    (by cases b <;> rfl) ((track b).length-1)
  rw [show (Launch.pulses b).length+1+((track b).length-1)=duration b by cases b <;> rfl,
    show 1+((track b).length-1)=(track b).length by cases b <;> rfl,
    List.append_assoc (program g b)] at h
  rw [entry,site,List.append_assoc (writeState p _),h]
  exact normalize _ _ _

def follow (b : Bool) (r : Tape) (s : State) :=
  convert (terminal b::r) (r++[s.write]) s.ones

theorem post {n : Nat} {b : Bool} {p : Digit} {g : Bool → Tape} {s : State} {r v : Tape}
    (e : Sends r (Memory.data n) r v) (h : g b=follow b r s) :
    turns (entry p (site p g) (count n b)) (duration b+r.length+1) =
      pre s.ones (send s.write v) := by
  have a : Sends (terminal b::r) (g b) (r++[s.write]) s.ones := by
    rw [h]; exact realizes _ _ _ (by simp)
  have z := a.join (e.thenRun (Sends.row
    (show send s.write v=⟨(send s.write v).write,(send s.write v).ones⟩ from rfl)))
  have t := Fifo.Scale.closes (p:=terminal b) (q:=(send s.write v).write)
    (a:=g b++Memory.data n) (i:=terminal b::r) (by rw [z.1];rfl)
  rw [z.2,List.length_cons] at t
  rw [Nat.add_assoc,turns.add,start,t]
  rfl

def link (m : Fin 6) (d : Nat) (q : Digit) (t : Tape) (b : Bool) :=
  follow b (Rebase.history m) (turn (entry q t d))
def runtime (b : Bool) (m : Fin 6) := duration b+(Rebase.history m).length

theorem tick (n : Nat) (b : Bool) (p q : Digit) (g : Bool → Tape) (m : Fin 6)
    (d : Nat) (t : Tape) (h : g b=link m d q t b) :
    turn (turns (entry p (site p g) (count n b)) (runtime b m)) =
      turn (entry q t (d+Rebase.scalar m*n)) := by
  have k := post (b:=b) (n:=n) (p:=p) (g:=g) (s:=turn (entry q t d))
    (Rebase.stretch m n) h
  rw [Rebase.many] at k
  change turns _ (duration b+(Rebase.history m).length+1)=
    send q (t++rep unit (d+Rebase.scalar m*n))
  rw [k,rep.add,←List.append_assoc,send.append]
  rfl

def finish (b : Bool) (s : State) := follow b Trio.Branch.dropAll s
def finalCost (b : Bool) := duration b+Trio.Branch.dropAll.length+1

theorem endStep (n : Nat) (b : Bool) (p : Digit) (g : Bool → Tape)
    (s : State) (h : g b=finish b s) :
    turns (entry p (site p g) (count n b)) (finalCost b)=s := by
  have e : Sends Trio.Branch.dropAll (Memory.data n) Trio.Branch.dropAll [] := by
    have a : rep [] n=[] := by
      induction n with
      | zero => rfl
      | succ i ih => rw [rep,ih];rfl
    have k := Fifo.Scale.copies Trio.Branch.erase n
    rw [a] at k
    exact k
  rw [finalCost,post (s:=s) e h]
  change State.mk _ (s.ones++[])=s
  rw [List.append_nil]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient
