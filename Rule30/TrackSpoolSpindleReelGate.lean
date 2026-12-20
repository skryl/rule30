import Rule30.TrackSpoolSpindleReel

/-!
A raw reread operation. Both byte-level outputs are selected by
one-hot tags. The incoming carrier is recovered from that operation's
generated Z strip, including for the suppressed-output case.
-/
namespace Rule30.TrackSpool.Spindle.Reel
open HiddenTile (Strip)
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open Pass (Letter printed)
open Burst (Symbol)
open Ruler (frame)
set_option maxHeartbeats 3200000

def Y (x : Row) (j : Int) (c : Token) (a : Symbol) := Strip x j 12 (first c a)
def Z (x : Row) (j : Int) (o : Op) (a : Symbol) := Strip x j 8 (second o.1 a o.2)
def readY (x : Row) (j : Int) : Word :=
  if x (j+8) ^^ x (j+9) then paper x j 12 else []
def spotY (x : Row) (j : Int) := readY (frame x 7) (j-14)
def y (a : Symbol) (o : Op) := printed output (claim o.1 a)
def z (a : Symbol) (o : Op) := printed input (Burst.accept (claim o.1 a) o.2)

variable {x : Row} {j : Int} {c : Token} {a : Symbol} {o : Op}
  {ps : List Part} {keep : Bool}

theorem Y.read (h : Y x j c a) : readY x j=printed output (claim c a) := by
  let d := first c a
  have q : paper x j 12=List.ofFn (fun i : Fin 12 => d.testBit (11-i.val)) := by
    unfold paper
    congr 1
    funext i
    exact h _ (by omega)
  have p : x (j+8)=d.testBit 8 := h 8 (by decide)
  have f : x (j+9)=d.testBit 9 := h 9 (by decide)
  rw [readY,q,p,f]
  exact (table c a false).2.2.2.2.2.2.2.2.1

theorem Z.read (h : Z x j o a) : Burst.readZ x j=z a o := by
  let d := second o.1 a o.2
  have q : paper x j 8=List.ofFn (fun i : Fin 8 => d.testBit (7-i.val)) := by
    unfold paper
    congr 1
    funext i
    exact h _ (by omega)
  have p : x (j+6)=d.testBit 6 := h 6 (by decide)
  have f : x (j+7)=d.testBit 7 := h 7 (by decide)
  rw [Burst.readZ,q,p,f]
  exact (table o.1 a o.2).2.2.2.2.2.2.2.2.2

theorem issue (h : Letter x j (a.map Bool.not))
    (s : StripPlan.Ready x j (p c a.isSome::ps)) :
    Y (frame x 7) (j-14) c a ∧ StripPlan.Ready (frame x 7) (j-14) ps := by
  have g := table c a false
  obtain ⟨u,v⟩ := Burst.room h g.1 4
  have d := HiddenTile.Pace.join s.first v (p c a.isSome).bound
  refine ⟨(Quotient.Delay.Select.steps d 7).trim (Nat.le_refl _) (g.2.2.2.2.2.1 u),?_⟩
  exact s.again (by intro i l;change i+14<2*7 at l;omega)

theorem Y.consume (h : Y x j c a)
    (s : StripPlan.Ready x j (q c a.isSome keep::ps)) :
    Z (frame x 10) (j-13) (c,keep) a ∧ StripPlan.Ready (frame x 10) (j-13) ps := by
  have g := table c a keep
  obtain ⟨u,v⟩ := Burst.room h g.2.1 3
  have d := HiddenTile.Pace.join s.first v (q c a.isSome keep).bound
  refine ⟨(Quotient.Delay.Select.steps d 10).trim (Nat.le_refl _) (g.2.2.2.2.2.2.1 u),?_⟩
  apply StripPlan.Ready.again s
  intro i l
  change i+13<2*10 at l
  rw [h _ (by omega)]
  exact g.2.2.2.1 ⟨_,by omega⟩

theorem Z.recover (h : Z x j o a)
    (s : StripPlan.Ready x j (r o.1 a.isSome o.2::ps)) :
    Letter (frame x 7) (j-12) (a.map Bool.not) ∧ StripPlan.Ready (frame x 7) (j-12) ps := by
  have g := table o.1 a o.2
  obtain ⟨u,v⟩ := Burst.room h g.2.2.1 2
  have d := HiddenTile.Pace.join s.first v (r o.1 a.isSome o.2).bound
  refine ⟨(Quotient.Delay.Select.steps d 7).trim (Nat.le_refl _) (g.2.2.2.2.2.2.2.1 u),?_⟩
  apply StripPlan.Ready.again s
  intro i l
  change i+12<2*7 at l
  rw [h _ (by omega)]
  exact g.2.2.2.2.1 ⟨_,by omega⟩

theorem action (h : Letter x j (a.map Bool.not))
    (s : StripPlan.Ready x j (parts a.isSome o++ps)) :
    spotY x j=y a o ∧ Burst.spotZ x j=z a o ∧
    Letter (frame x 24) (j-39) (a.map Bool.not) ∧
    StripPlan.Ready (frame x 24) (j-39) ps := by
  simp only [parts,List.cons_append,List.nil_append] at s
  obtain ⟨u,d⟩ := issue h s
  obtain ⟨v,t⟩ := u.consume d
  obtain ⟨g,l⟩ := v.recover t
  rw [←Ruler.add,show j-14-13=j-27 by omega] at v
  rw [←Ruler.add,←Ruler.add,show j-14-13-12=j-39 by omega] at g l
  exact ⟨u.read,v.read,g,l⟩

end Rule30.TrackSpool.Spindle.Reel
