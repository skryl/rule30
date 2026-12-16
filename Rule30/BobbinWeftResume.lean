import Rule30.BobbinWeftReturn
import Rule30.CyclicScanBobbinSyncUniform

/-! The second negative route resumes an arbitrary original-five
computation, starting just after its first sweep. Every leading low
is really emitted. The source program and command phase are unchanged. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
open Fifo (phase scan children)
set_option Elab.async false

def opening (v : Word) := (copies B (v.length+3)++v)++zeros (44*v.length+42)
def resume (v : Word) := zeros (v.length+3)++line source v v.length

theorem prefixSize (v : Word) : (opening v).length=originSize v.length := by
  simp [opening,zeros,copies.length,B,originSize]
  omega

theorem resumed (v : Word) : line source (opening v) (opening v).length=resume v := by
  have e := Fifo.produced (opening v) 0
  have d := Fifo.produced v 0
  rw [Nat.zero_add] at e d
  refine e.trans ?_
  change children (scan 0 (opening v)).ones=_
  change line source v v.length=children (scan 0 v).ones at d
  rw [resume,d]
  change _=zeros (v.length+3)++children (scan 0 v).ones
  rw [opening,scan.append,scan.append,(silent _).1]
  change children (((scan 0 (copies B _)).ones++(scan 0 v).ones)++
    (scan _ (zeros _)).ones)=_
  rw [lows,List.append_nil,children,List.flatMap_append,←children,(silent _).2]
  rfl

private theorem small (v : Word) (j : Nat) : (line source v j).length≤v.length+4*j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have b : (table source j).length≤5 := by
      have t : ∀a,(Fifo.birth a).length≤5 := by decide
      exact t (phase j)
    rw [tick]
    cases e : line source v j with
    | nil => exact Nat.zero_le _
    | cons f w =>
      rw [e,List.length_cons] at ih
      cases f <;> simp [takeOne] <;> omega

theorem resumeBound (v : Word) : (resume v).length≤capacity v.length := by
  have b := small v v.length
  rw [resume,List.length_append,zeros,copies.length,show [false].length=1 from rfl,capacity]
  omega

def route (raw g : Bool) (v : Word) :=
  if raw && !g then opening v else precursor g v
def result (raw g : Bool) (v : Word) :=
  if raw && !g then resume v else output g v

theorem routeSize (raw g : Bool) (v : Word) : (route raw g v).length=originSize v.length := by
  unfold route
  split
  · exact prefixSize _
  exact rawSize _ _

theorem routed (raw g : Bool) (v : Word) :
    line source (route raw g v) (route raw g v).length=result raw g v := by
  unfold route result
  split
  · exact resumed _
  exact generated _ _

theorem routeBound (raw g : Bool) (v : Word) : (result raw g v).length≤capacity v.length := by
  unfold result
  split
  · exact resumeBound _
  exact bound _ _

theorem mark (raw g : Bool) (v : Word) : ∃ y,result raw g v=g::y := by
  cases raw <;> cases g <;> exact ⟨_,rfl⟩

def Shot (x : Word) (j : Nat) (raw g : Bool) (v : Word) :=
  phase j=2 ∧ line source x j=result raw g v

variable {x v : Word} {j : Nat} {raw g : Bool}

theorem Shot.action (h : Shot x j raw g v) :
    ∃ y,line source x j=g::y ∧ line source x (j+1)=y++(if g then X else []) := by
  obtain ⟨y,e⟩ := mark raw g v
  have z := h.2.trans e
  refine ⟨y,z,?_⟩
  rw [tick,z,phaseX h.1]
  cases g <;> simp [takeOne]

theorem Shot.positive (h : Shot x j raw true v) : Hit x j true v := by
  cases raw <;> exact h

theorem Shot.carries (h : Shot x j true false v) (k : Nat) :
    phase (j+3+k)=phase k ∧
    line source x (j+3+(v.length+k))=line source v (v.length+k) := by
  have q : j%5=2 := congrArg Fin.val h.1
  have u (n : Nat) : phase (j+3+n)=phase n := by
    apply Fin.ext
    change (j+3+n)%5=n%5
    omega
  have g : line source x j=zeros (v.length+3)++line source v v.length := h.2
  have e := Fifo.sweep g
  rw [lows,show children []=[] from rfl,List.append_nil,zeros,copies.length,
    show [false].length=1 from rfl,Nat.one_mul,show j+(v.length+3)=j+3+v.length by omega] at e
  rw [←Nat.add_assoc]
  exact ⟨u _,Fifo.Circuit.follows (u _) e _⟩

theorem Shot.unlimited (h : Shot x j true false v) (a : ∀i,line source v i≠[]) (t : Nat) :
    line source x t≠[] := by
  intro z
  have f := Bobbin.blank _ t (j+3+v.length) z
  rw [show t+(j+3+v.length)=j+3+(v.length+t) by omega,(h.carries t).2] at f
  exact a _ f

end Rule30.ForwardLoom.Bobbin.Weft
