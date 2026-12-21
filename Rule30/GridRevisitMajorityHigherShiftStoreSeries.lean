import Rule30.GridRevisitMajorityHigherShiftStoreTransfer

/-!
Any finite sequence of controlled transfers. Between successive
NANDs, allow arbitrary serial subtractions and Boolean commands.
A common schedule locates each generated operand and its two
subsequent writes. No stage inspects the value of a prior result
at initialization.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Diagonal (Tape)
open Diagonal.Packets (readAt)
open LampStop.Borrow.Script (Job ticks value)
open Word (Line)
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
set_option Elab.async false

abbrev Step := List Job × Function
def series : List Step → Tape → Tape
  | [],f => f
  | (q,k)::r,f => supply q (transfer k (series r f))
def eval : List Step → Bool → Bool
  | [],b => b
  | (q,k)::r,b => eval r (output k (value b q))
def cost : List Step → Nat
  | [] => 0
  | (q,_)::r => ticks q+468+cost r
def travel : List Step → Nat
  | [] => 0
  | (q,_)::r => ticks q+380+travel r

variable {x : Row} {p : Int} {b : Bool} {f : Tape} {a r : List Step} {q : List Job} {k : Function}

theorem shift (r : List Step) : cost r=travel r+88*r.length := by
  induction r with
  | nil => rfl
  | cons s r ih =>
    rcases s with ⟨q,k⟩
    rw [cost,travel,List.length_cons,ih]
    omega

theorem together (a r : List Step) (f : Tape) : series (a++r) f=series a (series r f) := by
  induction a with
  | nil => rfl
  | cons s a ih =>
    rcases s with ⟨q,k⟩
    rw [List.cons_append,series,series,ih]

theorem perform (h : Line x p (false,b) (series r f)) :
    Line (run x (cost r)) (p-↑(travel r)) (false,eval r b) f := by
  induction r generalizing x p b with
  | nil => simpa [cost,travel,run,eval,series] using h
  | cons s r ih =>
    rcases s with ⟨q,k⟩
    rw [series] at h
    have w := ih (execute (runScript h))
    rw [←run_add,←run_add,←Nat.add_assoc,show p-↑(ticks q)-380-↑(travel r)=p-↑(ticks q+380+travel r:Nat) by omega] at w
    exact w

theorem arriveAt (h : Line x p (false,b) (series (a++(q,k)::r) f)) :
    Line (run x (cost a+ticks q)) (p-↑(travel a)-↑(ticks q))
      (false,value (eval a b) q) (transfer k (series r f)) := by
  rw [together,series] at h
  rw [run_add]
  exact runScript (perform h)

theorem visit (h : Line x p (false,b) (series (a++(q,k)::r) f)) :
    let d := value (eval a b) q
    let g := low k d
    let u := other k d
    let t := cost a+ticks q
    let j := p-↑(travel a)-↑(ticks q)
    Loaded (run x (t+318)) (j-318) (state g u) ∧
      Loaded (run x (t+424)) (j-424) ⟨90,after (g && u)⟩ ∧
      Line (run x (t+468)) (j-380) (false,!(g && u)) (series r f) := by
  have y := arriveAt h
  obtain ⟨v,z⟩ := issue y
  have l := (collect v z).1
  rw [←run_add,←run_add,show (318:Nat)+106=424 by rfl,
    show p-↑(travel a)-↑(ticks q)-318-106=p-↑(travel a)-↑(ticks q)-424 by omega] at l
  rw [←run_add] at v
  have t := execute y
  rw [←run_add] at t
  exact ⟨v,l,t⟩

theorem changed (h : Line x p (false,b) (series (a++(q,k)::r) f)) :
    let d := value (eval a b) q
    let T := cost a+ticks q+318
    let j := p-↑(travel a)-↑(ticks q)-318
    let y := interrupt (run x T) j
    Line (run y (150+cost r)) (p-↑(travel a)-↑(ticks q)-380-↑(travel r))
      (false,eval r (output k d ^^ low k d)) f := by
  have w := perform (intervene (arriveAt h))
  rw [←run_add,←run_add] at w
  exact w

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
