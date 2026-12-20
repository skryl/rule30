import Rule30.BobbinRelayReset
import Rule30.BobbinStationFoldSource

/-!
Five-rule FIFO correspondence. Use two low control operands and
arbitrarily many data bits in the NAND fold. Three selected generated
highs per data bit match three stationary cells in chronological
order through the first true result. The physical alarm is independent
of this identification and needs no schedule.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word line)
open Quad.Command.BobbinStation.Bank
open Array.Source (circuit exhausts)
open Fold.Source (stages)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1100000

def initial (w : Word) := Array.Source.tape w false false
def result (w : Word) := Fifo.Action.result (false::false::w) (circuit w.length)
def position (w : Word) (k j : Nat) := 3+w.length+3*k+j
def high (w : Word) (k j : Nat) :=
  Fifo.Exact.date Fifo.Exact.verdict (false::false::w) (circuit w.length) (position w k j)
def time (k j : Nat) := if j=0 then Lanes.arrival k else if j=1 then turn k+period
    else turn k+period+period
def site (j : Nat) : Int := if j=0 then 2446 else if j=1 then 5 else 7
def sample (x : Row) (k j : Nat) := run x (time k j) (site j)
def value (b : Bool) (j : Nat) := if j=1 then b else !b

variable {w : Word} {k i j l m : Nat}

theorem command (g : Clear w k) (u : j<3) :
    sample (row w) k j=value (letter w k) j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with h|h|h <;> subst j
  · rw [sample,time,if_pos rfl,site,if_pos rfl]; exact (installed g).1
  · have a := (back (letter w k) k).word 5 (by cases letter w k <;> decide)
    rw [start,←run_add] at a
    change run (row w) (turn k+period) 5=letter w k
    rw [show (0:Int)+↑(5:Nat)=5 by decide] at a
    rw [localRow g (by rw [address];unfold turn period;omega),←a]
    cases letter w k <;> decide
  simp only [sample,time,site,value,if_neg (by decide : ¬ (2:Nat)=0),if_neg (by decide : ¬ (2:Nat)=1)]
  exact (output g).2.2

private theorem getStage (g : Clear w k) (a : k<w.length) (u : j<3) :
    (stages false w)[3*k+j]?=some (value (letter w k) j) := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp at a
    | cons b v =>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with h|h|h <;> subst j <;> rfl
  | succ k ih =>
    cases w with
    | nil => simp at a
    | cons b v =>
      have z : b=false := g 0 (by omega)
      subst b
      have c : Clear v k := fun i h => g (i+1) (by omega)
      rw [stages,show 3*(k+1)+j=3*k+j+1+1+1 by omega]
      simp only [List.getElem?_cons_succ,Bool.false_or]
      exact ih c (by simpa using a)

theorem selectedHigh (g : Clear w k) (a : k<w.length) (u : j<3) :
    (result w)[position w k j]?=some (sample (row w) k j) := by
  rw [command g u,result,Fifo.Action.result,Fold.Source.complete,
    List.getElem?_append_right (by simp [position];omega),
    show position w k j-(false::false::w).length=3*k+j+1 by simp [position];omega,
    List.getElem?_cons_succ]
  exact getStage g a u

theorem generated (g : Clear w k) (a : k<w.length) (u : j<3) :
    let t := high w k j
    let b := sample (row w) k j
    Fifo.phase t=Fifo.Exact.phaseOf b ∧
      ∃ ys,line source (initial w) t=true::ys ∧
        line source (initial w) (t+1)=ys++Fifo.Exact.mark b := by
  obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp (selectedHigh g a u)
  dsimp only
  rw [←e]
  exact Fifo.Exact.generated _ _ _ _ l

theorem ordered (g : Clear w k) (a : k<w.length) (u : j<3)
    (v : m<3) (e : l<k ∨ (l=k ∧ m<j)) :
    high w l m<high w k j ∧ time l m<time k j ∧ time k j<date k := by
  have f := (List.getElem?_eq_some_iff.mp (selectedHigh g a u)).choose
  refine ⟨Fifo.Exact.increasing _ _ _ _ _ (by unfold position;omega) f,?_⟩
  unfold time date Lanes.arrival turn period
  split <;> split <;> repeat' first | omega | split

theorem equivalent (w : Word) :
    ((∃ t,line source (initial w) t=[]) ↔ detector.eventually (row w)) ∧
    ((∃ t,line source (initial w) t=[]) ↔ ∃ t,found (row w) t) := by
  rw [initial,exhausts,(answer w).1,(answer w).2]
  simp [Array.Source.answer,List.contains_iff_mem]

theorem fixed :
    ∃ e : Encoding,∃ c : Nat,∀ w,
      e.row w=row w ∧ (e.data w).length≤c+208611*w.length ∧
      ((∃ t,line source (initial w) t=[]) ↔ detector.eventually (e.row w)) ∧
      ((∃ t,line source (initial w) t=[]) ↔ ∃ t,found (e.row w) t) ∧
      ∀ k,First w k →
        detector.fires (run (e.row w) (140039+208611*k)) ∧
        ∀ t<140039+208611*k,¬detector.fires (run (e.row w) t) := by
  obtain ⟨e,c,z⟩ := common
  refine ⟨e,c,fun w => ⟨(z w).1,(z w).2,?_⟩⟩
  rw [(z w).1]
  refine ⟨(equivalent w).1,(equivalent w).2,fun k g => ?_⟩
  rw [←tick]
  exact ⟨(first g).1,(first g).2.1⟩

end Rule30.ForwardLoom.Bobbin.Relay
