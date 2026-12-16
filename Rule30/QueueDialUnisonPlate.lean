import Rule30.QueueDialUnison

/-! The full receiver-side half-line at a scheduled launch
is independent of the incoming bit and the whole upper row.
This includes the strip obtained by backward fitting. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Collision (machine input now late price strobe tail q Wire sample)
set_option maxRecDepth 4096

def trim (x : Row) : Row := fun i => if i<0 then x i else false

theorem finite (x : Row) : Edge.Finite (trim x) :=
  ⟨0,fun _ h => by rw [trim,if_neg (by omega)]⟩

variable (s : Wire) (b : Bool)

theorem lower (i : Int) (l : i<s.cut) :
    frame (trim (s.line b)) s.span i=Coupler.install (s.cut-31) true i := by
  have f : frame (trim (s.line b)) s.span i=frame (Copper.plug (s.top false) s.cut s.span) s.span i := by
    rw [frame,frame]
    apply light_cone
    intro j _ hi
    unfold Wire.cut at l
    rw [trim,if_pos (by omega),Wire.line,if_neg (by omega)]
  exact f.trans (Copper.lower _ _ _ _ _ l)

theorem near (i : Int) (l : s.cut≤i) :
    trim (s.line b) i=decide (i=s.cut) := by
  rw [trim]
  split
  · rename_i h
    rw [Wire.line,if_neg (by omega),Copper.plug,Copper.upper _ _ _ _ _ l,
      Wire.top,if_neg (by omega),if_neg (by omega)]
  have z := s.pos
  rw [decide_eq_false (by unfold Wire.cut;omega)]

theorem common (a : Wire) (c : Bool) (h : s.span=a.span) (i : Int) (e : i<0) :
    s.line b i=a.line c i := by
  have p : s.cut=a.cut := by rw [Wire.cut,Wire.cut,h]
  have f (j : Int) (l : s.cut≤j) :
      trim (s.line b) j=trim (a.line c) j := by rw [near _ _ j l,p,near _ _ _ (by omega)]
  have g : ∀j≥i,frame (trim (s.line b)) s.span j=frame (trim (a.line c)) s.span j := by
    intro j _
    by_cases k : s.cut≤j
    · exact Ruler.same f _ _ k
    rw [lower _ _ _ (by omega),p,h,lower _ _ _ (by omega)]
  have z := Edge.previous (finite _) (finite _) g i (Int.le_refl _)
  rwa [trim,trim,if_pos e,if_pos e] at z

structure Matched (a : Wire) : Prop where
  same : s.time=a.time
  flight : s.span=a.span
  links : s.extra=a.extra

namespace Matched
variable {s} {a : Wire} (m : Matched s a)
include m

theorem joint : s.tip=a.tip ∧ s.contact=a.contact ∧ s.report=a.report := by
  simp only [Wire.tip,Wire.hub,Wire.contact,Wire.links,Wire.report,m.same,m.flight,m.links,
    and_self,True.intro]

theorem sameWest (c : Bool) (i : Int) (l : i<s.tip) :
    run (s.seed b) s.time i=run (a.seed c) a.time i := by
  rw [s.installed,a.installed,Wire.board,Wire.board,Copper.place,Copper.place,←m.joint.1]
  exact common s b a c m.flight _ (by omega)

theorem approach (c : Bool) (t : Nat) (i : Int) (l : i<s.tip-↑t) :
    run (s.seed b) (s.time+t) i=run (a.seed c) (a.time+t) i := by
  rw [run_add,run_add]
  exact light_cone (fun j _ k => m.sameWest b c j (by omega))

theorem swapped (t : Nat) (l : t<s.span) :
    run (s.seed b) (s.time+t) (s.tip-↑t)=b ∧
    run (a.seed (!b)) (a.time+t) (s.tip-↑t)= !b ∧
    (∀i<s.tip-↑t,run (s.seed b) (s.time+t) i=run (a.seed (!b)) (a.time+t) i) := by
  refine ⟨s.path b t l,?_,fun i e => m.approach b (!b) t i e⟩
  rw [m.joint.1]
  exact a.path _ _ (by rw [←m.flight];exact l)

end Matched
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
