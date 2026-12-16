import Rule30.CopperGuardDuetSimulation
import Rule30.BobbinBoardWindow

/-! A visible deadline for every GuardDuet board, at every boot tick
up to the scheduled report. No source matching, header high, or
access to the board's internal parameters is needed in the test. -/
namespace Rule30.ForwardLoom.Bobbin.Weft.Deadline
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
open BoardBound (Last rightEnd beforeEnd scan segment scan_eq)
open Watched (alarm)
set_option Elab.async false
set_option maxRecDepth 12000

def Installed (x : Row) := ∃ (b : Board) (t : Nat), t≤b.due ∧ x=run b.row t
def budget (e : Encoding) (w : List Bool) := 533*rightEnd e w/147
def answer (e : Encoding) (w : List Bool) :=
  let n := budget e w
  scan n (segment (e.row w) (-↑n) (2*n+2))

private theorem empty (t : Nat) : run (fun _ => false) t=(fun _ => false) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

variable (b : Board)

theorem location : 147*↑b.due<533*(b.pin-b.shift) := by
  have l := b.near
  have g := b.duration
  unfold Board.due Copper.GuardCompact.due Board.shift Board.station Board.cut Board.links
    Copper.GuardCompact.links Copper.GuardCompact.bound
  omega

private theorem high : ∃ j,b.pin≤j ∧ b.line j=true := by
  apply Classical.byContradiction
  intro z
  have q (i : Int) (a : b.pin≤i) : b.line i=false := by
    cases e : b.line i
    · rfl
    exact (z ⟨i,a,e⟩).elim
  have f := Ruler.same (y:=fun _ => false) q b.half b.pin (Int.le_refl _)
  rw [Ruler.frame,Ruler.frame,empty] at f
  exact (b.baseClock.change (b.index+1)).1 (f.trans (q _ (Int.le_refl _)).symm)

theorem span (t : Nat) :
    ∃ r,Last (run b.row t) r ∧ 147*b.due+533*t<533*r ∧
      (↑r:Int)<b.lodge.roof-b.shift+↑t := by
  obtain ⟨i,e,g⟩ := high b
  obtain ⟨j,a⟩ := exists_rightmost (x:=b.line) (y:=fun _ => false)
    (r:=b.lodge.roof) (fun f => Bool.false_ne_true ((congrFun f i).symm.trans g))
    (fun k l => b.lodge.clear [] k (Int.le_of_lt l))
  have q : i≤j := by
    apply Int.le_of_not_gt
    intro z
    exact Bool.false_ne_true ((a.2 _ z).symm.trans g)
  have u : j<b.lodge.roof := by
    apply Int.lt_of_not_ge
    intro z
    exact a.1 (b.lodge.clear [] _ z)
  have := location b
  let r := (j+↑t-b.shift).toNat
  have p : (↑r:Int)=j+↑t-b.shift := by unfold r;omega
  refine ⟨r,?_,by omega,by omega⟩
  have m := a.after t
  rw [empty] at m
  constructor
  · rw [b.placed,Copper.translate,p,show b.shift+(j+↑t-b.shift)=j+↑t by omega]
    cases z : run b.line t (j+↑t)
    · exact (m.1 z).elim
    rfl
  intro k l
  rw [b.placed,Copper.translate]
  exact m.2 _ (by omega)

theorem prompt (t : Nat) (a : t≤b.due) (h : alarm.eventually (run b.row t)) :
    ∃r, Last (run b.row t) r ∧ 147*(b.due-t)<533*r ∧
      Watched.Control.First (run b.row t) (b.due-t) := by
  obtain ⟨r,f,u,_⟩ := span b t
  obtain ⟨n,g⟩ := h
  rw [←run_add] at g
  have h := b.report (b.decision.mp ⟨_,g⟩)
  refine ⟨r,f,by omega,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le a]
    exact h.1
  intro v l
  rw [←run_add]
  exact h.2 _ (by omega)

theorem physical {e : Encoding} {w : List Bool} (h : Installed (e.row w)) :
    answer e w=true ↔ alarm.eventually (e.row w) := by
  rw [answer,scan_eq]
  refine ⟨fun ⟨t,_,p⟩ => ⟨t,p⟩,?_⟩
  intro q
  obtain ⟨b,t,l,z⟩ := h
  rw [z] at q
  obtain ⟨r,m,g,d⟩ := prompt b t l q
  rw [←z] at m d
  have := beforeEnd m
  exact ⟨_,by unfold budget;omega,d.1⟩

abbrev Compiler := Two.CM.Table → Two.CM.State → List Bool

theorem decides (e : Encoding) (c : Compiler)
    (image : ∀p s,Installed (e.row (c p s)))
    (sound : ∀p s,alarm.eventually (e.row (c p s)) ↔ Two.CM.Terminates p s) (p s) :
    answer e (c p s)=true ↔ Two.CM.Terminates p s :=
  (physical (image p s)).trans (sound p s)

end Rule30.ForwardLoom.Bobbin.Weft.Deadline
