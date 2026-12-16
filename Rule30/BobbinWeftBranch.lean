import Rule30.BobbinWeftSimulation

/-! Acceptance launches the real X and reads it back. Rejection
produces arbitrarily wide, fully parsed arrays. Both are observations
of the same runs as the fixed all-tick detector. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line table)
open Fifo (phase)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

variable (p : Task) (x y : Word)

def launch := index p x.length y.length
def limit := endAt p x.length y.length
def size := capacity p.fields.length
def entry := launch p x y+2
def data := true::values p x y

theorem tested :
    phase (launch p x y)=2 ∧ table source (launch p x y)=X ∧
    seen p x y (launch p x y) (result p.raw (p.accept x) (values p x y)) ∧
    ∃ v,seen p x y (launch p x y) (p.accept x::v) ∧
      seen p x y (launch p x y+1) (v++(if p.accept x then X else [])) := by
  have h := sourceHit p x y
  have a : active p x y (launch p x y) := through _ _ _ (by unfold launch endAt;omega)
  have b : active p x y (launch p x y+1) := through _ _ _ (by unfold launch endAt;omega)
  obtain ⟨v,z,q⟩ := h.action
  exact ⟨h.1,phaseX h.1,read _ _ _ a h.2,v,read _ _ _ a z,read _ _ _ b q⟩

theorem echo (e : p.accept x=true) :
    let j := launch p x y
    let r := j+size p
    seen p x y (j+1) (zeros (size p-1)++X) ∧ phase r=2 ∧ seen p x y r X ∧
    seen p x y (r+1) [true,false,false,false] ∧ table source (r+1)=[false] ∧
    seen p x y (r+2) (zeros 4) := by
  have h := sourceHit p x y
  rw [e] at h
  have z := returned h.positive
  have a := firstWrite h.positive
  rw [fields] at z a
  dsimp only
  refine ⟨read _ _ _ (through _ _ _ ?_) a,z.1,read _ _ _ (through _ _ _ ?_) z.2.1,
    read _ _ _ (through _ _ _ ?_) z.2.2.1,z.2.2.2.1,read _ _ _ (through _ _ _ ?_) z.2.2.2.2⟩
  all_goals unfold endAt launch
  all_goals try unfold size
  all_goals omega

theorem final (e : p.accept x=true) :
    (∀ i,i<limit p x y → ¬seen p x y i []) ∧
    seen p x y (limit p x y) [] ∧ time p x y (limit p x y)<due p x y ∧
    Watched.Control.First (row p x y) (due p x y) := by
  refine ⟨?_,read _ _ _ (through _ _ _ (Nat.le_refl _))
    ((last _ _ _ _).mpr ⟨e,Nat.le_refl _⟩),completion p x y e,report p x y e⟩
  intro i l h
  have z := (unique _ _ _ (through p x y (Nat.le_of_lt l)) i []).mp h
  exact Nat.not_le_of_lt l (((last _ _ _ i).mp z.2.symm).2)

theorem forever (e : p.accept x=false) (i : Nat) : active p x y i := by
  intro j _ z
  exact Bool.false_ne_true (e.symm.trans ((last p x y j).mp z).1)

theorem loaded (a : p.raw=false) (e : p.accept x=false) : ArrayAt (seed p x y) (entry p x y) (data p x y) := by
  have h := sourceHit p x y
  rw [a,e] at h
  exact skipped (v:=values p x y) h

theorem stagesSeen (a : p.raw=false) (e : p.accept x=false) (r : Nat) :
    let v := data p x y
    let i := atSweep (entry p x y) v.length r
    seen p x y (i 0) (bank X r v) ∧ seen p x y (i 1) (bank P r v) ∧
      seen p x y (i 2) (bank Z r v) := by
  have g := stages (loaded p x y a e) r
  exact ⟨read _ _ _ (forever p x y e _) g.1.2,read _ _ _ (forever p x y e _) g.2.1.2,
      read _ _ _ (forever p x y e _) g.2.2.2⟩

theorem elapsed (e : p.accept x=false) (i : Nat) : i≤time p x y i := by
  induction i with
  | zero => omega
  | succ i ih => exact Nat.lt_of_le_of_lt ih (earlier _ _ _ (forever p x y e _) (Nat.lt_succ_self _))

theorem unlimited (a : p.raw=false) (e : p.accept x=false) (h : Nat) :
    ∃ i v,h<i ∧ h<time p x y i ∧ h<List.length v ∧ seen p x y i v ∧
      ∀ t, ¬Watched.alarm.fires (run (row p x y) t) := by
  obtain ⟨i,q,b⟩ := grows (loaded p x y a e) (List.cons_ne_nil _ _) h
  exact ⟨i,_,q,Nat.lt_of_lt_of_le q (elapsed p x y e _),b,
    read _ _ _ (forever p x y e _) rfl,quiet _ _ _ e⟩

end Rule30.ForwardLoom.Bobbin.Weft
