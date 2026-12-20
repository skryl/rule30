import Rule30.TrackSpoolSpindleWatchFourRailFifoCompiler

/-!
A complete physical command acts on all seven words without
specialization to the incoming queue. The command duration and
width depend only on its table.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
open Ruler (frame)
open StripPlan (Part)
set_option maxRecDepth 6800
set_option maxHeartbeats 6200000

def path (u : List Gate) := u.map gate
def time (u : List Gate) := ((path u).map Part.ticks).sum
def span (u : List Gate) := StripPlan.width (path u)
def ticks (f : Map) := time (compile f)
def width (f : Map) := span (compile f)

theorem cons (a : Gate) (u : List Gate) :
    time (a::u)=(gate a).ticks+time u ∧ span (a::u)=(gate a).width+span u := by
  simp [time,path,span,StripPlan.width]

theorem bounds (f : Map) : 1470≤ticks f ∧ ticks f≤2205 ∧ 2520≤width f ∧ width f≤3570 := by
  have l (u : List Gate) : 14*u.length≤time u ∧ time u≤21*u.length ∧
      24*u.length≤span u ∧ span u≤34*u.length := by
    induction u with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
    | cons a u ih =>
      have v := (facts.2.1 a).2
      have b := (by decide : ∀a : Gate,14≤(gate a).ticks ∧ 24≤(gate a).width) a
      rw [List.length_cons,(cons _ _).1,(cons _ _).2]
      omega
  have g := l (compile f)
  rw [size] at g
  exact g

variable {x : Row} {j : Int} {q : Q} {u : List Gate} {ps : List Part} {f : Map}

theorem route (h : Port x j q) (s : StripPlan.Ready x j (path u++ps)) :
    Port (frame x (time u)) (j-↑(span u)) (execute u q) ∧
    StripPlan.Ready (frame x (time u)) (j-↑(span u)) ps := by
  induction u generalizing x j q with
  | nil =>
    rw [show time []=0 by rfl,show span []=0 by rfl,Ruler.origin,Int.natCast_zero,Int.sub_zero]
    exact ⟨h,s⟩
  | cons a u ih =>
    have g : path (a::u)=gate a::path u := rfl
    rw [g,List.cons_append] at s
    obtain ⟨b,r⟩ := tick h s
    rw [(cons _ _).1,Ruler.add,(cons _ _).2,
      show j-↑((gate a).width+span u:Nat)=j-↑(gate a).width-↑(span u) by omega]
    exact ih b r

theorem applyMap (h : Port x j q) (s : StripPlan.Ready x j (path (compile f)++ps)) :
    Port (frame x (ticks f)) (j-↑(width f)) (f q) ∧
    StripPlan.Ready (frame x (ticks f)) (j-↑(width f)) ps := by
  have a := route h s
  rw [correct] at a
  exact a

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
