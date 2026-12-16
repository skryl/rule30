import Rule30.ForwardLoomBobbinRingFacts

/-! A common timetable for arbitrary finite arrays. Every bit of each
cell and the trailer is regenerated, including all future selectors. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line)

abbrev Bank := List Pair
def body (i : Index) (gap : Bool) (w : Bank) := w.flatMap (cell i gap)
def page (i : Index) (w : Bank) := body i false w ++ trailer i
def seed (w : Bank) := body 0 true w ++ trailer 0
def work (w : Bank) := 17485*w.length
def start (w : Bank) := 24760*w.length+7659
def period (w : Bank) := 4*work w+30630
def cost (i : Index) := [7659,7698,7673,7600][i.val]!
def stage : Nat → Index
  | 0 => 1
  | n+1 => stage n+1
def time (w : Bank) : Nat → Nat
  | 0 => start w
  | n+1 => time w n+(work w+cost (stage n))

structure Visible (x : Word) (w : Bank) (i : Index) (t : Nat) : Prop where
  atPhase : phase t=phi i
  atWord : line source x t=page i w

theorem bodyStep (i : Index) (gap : Bool) (w : Bank) :
    Part (phi i) (body i gap w) (phi i) (body (i+1) false w) := by
  induction w with
  | nil => exact Part.nil _
  | cons c w ih => exact (changes i gap c).join ih

theorem bodySize (i : Index) (gap : Bool) (w : Bank) :
    (body i gap w).length=size gap*w.length := by
  induction w with
  | nil => rw [List.length_nil,Nat.mul_zero];rfl
  | cons c w ih =>
    rw [body,List.flatMap_cons,List.length_append,length,←body,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem pageSize (i : Index) (w : Bank) : (page i w).length=work w+cost i := by
  rw [page,List.length_append,bodySize,trailerSize]
  rfl

theorem beginRun (w : Bank) : Visible (seed w) w 1 (start w) := by
  have a := ((bodyStep 0 true w).join (endStep 0)).whole
    (t:=0) (word:=seed w) rfl rfl
  rw [Nat.zero_add,List.length_append,bodySize,trailerSize] at a
  exact ⟨a.1,a.2⟩

theorem turn {x : Word} {w : Bank} {i : Index} {t : Nat} (h : Visible x w i t) :
    Visible x w (i+1) (t+(work w+cost i)) := by
  have a := ((bodyStep i false w).join (endStep i)).whole h.atPhase h.atWord
  rw [←page,pageSize] at a
  exact ⟨a.1,a.2⟩

theorem runs (w : Bank) (n : Nat) :
    Visible (seed w) w (stage n) (time w n) := by
  induction n with
  | zero => exact beginRun w
  | succ n ih => exact turn ih

theorem lap (w : Bank) (n : Nat) :
    stage (n+4)=stage n ∧ time w (n+4)=time w n+period w := by
  have e : ∀i : Index,i+1+1+1+1=i ∧ cost i+cost (i+1)+cost (i+1+1)+cost (i+1+1+1)=30630 :=
    by decide +kernel
  obtain ⟨a,b⟩ := e (stage n)
  simp only [stage,time,period]
  exact ⟨a,by omega⟩

theorem live (w : Bank) (t : Nat) : line source (seed w) t ≠ [] := by
  intro h
  have e : t ≤ time w t := by
    clear h
    have g : ∀i,0<cost i := by decide
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih => have := g (stage t); rw [time];omega
  have f := blank _ _ (time w t-t) h
  rw [Nat.add_sub_of_le e,(runs w t).atWord] at f
  have y := pageSize (stage t) w
  have g : ∀i,0<cost i := by decide
  have := g (stage t)
  rw [f,List.length_nil] at y
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
