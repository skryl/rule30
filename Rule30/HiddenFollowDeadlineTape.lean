import Rule30.HiddenFollowDeadlineBlock

/-!
Install a finite list of control blocks. No installer argument
contains the incoming bit, the delay count or the comparison.
Each block recreates its successor at a fixed common tick.
-/
namespace Rule30.HiddenFollow.Phase.Deadline
open HiddenTile
open Grid.Revisit.PhaseCounter
open Ruler (frame)

namespace Block

def load (b : Block) (j : Int) (w : Row) : Row :=
  let t := Restart.under (Dock.tone b.phase) (b.port j) b.cost w
  let y := place t (j-5721) 54 b.commands
  let z := Tally.patch y (j-738) 22 [.sample,.panel b.op]
  fun i => if i<j-738 then z i else (layer 0).testBit (i-(j-738)).toNat

variable {x w : Row} {j : Int} {b : Block} {d : Bool}

theorem placed (h : ∀i,i<j → x i=b.load j w i) :
    b.On x j ∧ ∀i,i<j-↑b.width →
      x i=Restart.under (Dock.tone b.phase) (b.port j) b.cost w i := by
  let t := Restart.under (Dock.tone b.phase) (b.port j) b.cost w
  let y := place t (j-5721) 54 b.commands
  let z := Tally.patch y (j-738) 22 [.sample,.panel b.op]
  have lo : ∀i,i<j-738 → z i=x i := by
    intro i l
    rw [h _ (by omega),load]
    dsimp only
    rw [if_pos l]
  have mid : ∀i,i<j-5721 → y i=x i := by
    intro i l
    rw [←lo _ (by omega)]
    exact (Tally.untouched y (j-738) 22 [.sample,.panel b.op] i (.inl
      (by change i<j-738-↑(4983:Nat);omega))).symm
  refine ⟨⟨?_,(Tally.installed _ _ _ _).congr lo,(cold _ _ _ _).congr mid⟩,?_⟩
  · intro i l
    rw [h _ (by omega),load]
    dsimp only
    rw [if_neg (by omega),show (j-738+↑i-(j-738)).toNat=i by omega]
  intro i l
  unfold width at l
  rw [←mid _ (by omega)]
  have e := (effects b false).1
  exact untouched t _ _ _ _ (.inl (by omega))

theorem pass (h : ∀i,i<j → x i=b.load j w i) (v : Input x j d) :
    run x 1040 (j-373)=d ∧
    Input (run x b.cost) (b.port j) (b.answer d) ∧
    ∀i,i<b.port j → run x b.cost i=w i := by
  obtain ⟨g,q⟩ := placed h
  refine ⟨g.cell v,g.next v,Dock.restore (p:=b.phase) ?_ ?_⟩
  · rw [port,Int.add_sub_cancel]
    exact q
  rw [port,Int.add_sub_cancel]
  intro k l
  exact (g.produce v).1 _ (by omega)

theorem finite {i : Int} (g : Restart.Past w i) (l : i≤b.port j) :
    Restart.Past (b.load j w) (i-4*↑b.cost) := by
  intro r k
  have e := (placed (b:=b) (j:=j) (w:=w) (x:=b.load j w) (fun _ _ => rfl)).2
  rw [e _ (by unfold port at l;omega)]
  exact g.underneath l _ _ _ k

end Block

def steps : List Block → Nat
  | [] => 0
  | b::v => b.cost+steps v

def port (j : Int) : List Block → Int
  | [] => j
  | b::v => port (b.port j) v

def eval (d : Bool) : List Block → Bool
  | [] => d
  | b::v => eval (b.answer d) v

def tape (j : Int) : List Block → Row → Row
  | [],w => w
  | b::v,w => b.load j (tape (b.port j) v w)

variable {x w : Row} {j : Int} {d : Bool} {u : List Block}

theorem travel (h : ∀i,i<j → x i=tape j u w i) (v : Input x j d) :
    Input (run x (steps u)) (port j u) (eval d u) ∧
    ∀i,i<port j u → run x (steps u) i=w i := by
  induction u generalizing x j d with
  | nil => exact ⟨v,h⟩
  | cons b u ih =>
    rw [tape] at h
    obtain ⟨_,q,g⟩ := Block.pass h v
    rw [steps,port,eval,run_add]
    exact ih g q

theorem port_le (j : Int) (u : List Block) : port j u≤j := by
  induction u generalizing j with
  | nil => exact Int.le_refl _
  | cons b u ih =>
    apply Int.le_trans (ih (b.port j))
    unfold Block.port Block.width Block.cost
    omega

theorem finite {i : Int} (g : Restart.Past w i) (l : i≤port j u) :
    Restart.Past (tape j u w) (i-4*↑(steps u)) := by
  induction u generalizing j with
  | nil => simpa only [steps,tape,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
  | cons b u ih =>
    rw [port] at l
    rw [tape,steps,show i-4*↑(b.cost+steps u:Nat)=i-4*↑(steps u)-4*↑b.cost by omega]
    exact Block.finite (ih l) (by have := port_le (b.port j) u;omega)

end Rule30.HiddenFollow.Phase.Deadline
