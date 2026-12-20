import Rule30.GridRevisitPhaseInfluence
import Rule30.HiddenFollowPhaseTapCore

/-!
A live cell repeatedly consumes a fresh instruction, D ← D OR X.
Each report is the input to the next gate. Replacing that one cell
preserves the local invariant with the new bit. Only the diagnostic
uses replacements, the computation is an ordinary orbit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fold
open HiddenFollow.Phase
open HiddenTile.Fir (view)
open HiddenTile.Relay (put)
open Tap (Core out delay start)
open Bridge (Arrival)
open Ruler (frame)

def code : List Bool → List Bool
  | [] => []
  | b::u => (!b)::true::code u

def step (b : Bool) := if b then 1538 else 1776
def duration : List Bool → Nat
  | [] => 0
  | b::u => step b + duration u

def width (u : List Bool) := distance (code u)
def result (d : Bool) (u : List Bool) := d || u.any id
def Live (x : Row) (j : Int) (d : Bool) (v : List Bool) := Core x j d ∧ Cold x j 531 v

variable {x : Row} {j : Int} {t : Nat} {s : State} {d e b : Bool} {v : List Bool}

theorem code_append (u w : List Bool) : code (u++w)=code u++code w := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [code,ih]

theorem width_append (u w : List Bool) : width (u++w)=width u+width w := by
  rw [width,width,width,code_append,distance_append]

theorem duration_append (u w : List Bool) : duration (u++w)=duration u+duration w := by
  induction u with
  | nil => simp [duration]
  | cons b u ih => simp [duration,ih,Nat.add_assoc]

theorem pick (s : State) (r : Cold x j s.phase (true::v)) (h : s.On x j) :
    Live (frame x (start s+1)) (j-1194) (Tap.value s) v := by
  rw [Cold] at r
  have z := route h r.1 (verified s true)
  have l : start s+1≤s.cost true := by cases s <;> decide
  rw [←show (span true:Int)=1194 by rfl]
  refine ⟨Tap.enter h r.1,(r.2.wait (fun i k => z.2 i (by omega))).rephase ?_⟩
  cases s <;> decide

theorem boot (h : Arrival x j 3 (Bridge.enter e) (1409+12*e.toNat))
    (r : Cold x j 3 (true::v)) :
    Live (frame x 1909) (j-1194) (!e) v := by
  have z := pick _ ((r.wait h.1).rephase h.2.2) h.2.1
  have a : 1409+12*e.toNat+(start (Bridge.enter e)+1)=1909 := by cases e <;> decide
  have y : Tap.value (Bridge.enter e)=(!e) := by cases e <;> decide
  rwa [←Ruler.add,a,y] at z

theorem Live.depart (h : Live x j d v) : Arrival x j 531 (out d) (delay d) := by
  obtain ⟨g,w⟩ := h.1.exit
  exact ⟨w,g,by cases d <;> decide⟩

theorem Live.advance (h : Live x j d ((!b)::true::v)) :
    Live (frame x (step b)) (j-↑(span (!b))-1194) (d || b) v := by
  have z := h.depart
  have r : Cold (frame x (delay d)) j (out d).phase ((!b)::true::v) :=
    (h.2.wait z.1).rephase z.2.2
  rw [Cold] at r
  obtain ⟨u,w⟩ := route z.2.1 r.1 (verified _ _)
  have a := pick _ ((r.2.wait w).rephase ((out d).cycle (!b))) u
  have y : Tap.value ((out d).next (!b))=(d || b) := by cases d <;> cases b <;> decide
  have l : delay d+(out d).cost (!b)+(start ((out d).next (!b))+1)=step b := by
    cases d <;> cases b <;> decide
  rwa [←Ruler.add,←Ruler.add,←Nat.add_assoc,l,y] at a

theorem Live.follow (u : List Bool) (h : Live x j d (code u++v)) :
    Live (frame x (duration u)) (j-↑(width u)) (result d u) v := by
  induction u generalizing x j d with
  | nil => simpa [code,width,distance,result,duration,Ruler.origin] using h
  | cons b u ih =>
    rw [code,List.cons_append,List.cons_append] at h
    have z := ih h.advance
    have a : width (b::u)=span (!b)+1194+width u := by
      unfold width;rw [code,distance,distance,show span true=1194 by rfl];omega
    have y : result (d || b) u=result d (b::u) := by simp [result,Bool.or_assoc]
    rw [←Ruler.add,y] at z
    rwa [duration,a,show j-↑(span (!b)+1194+width u:Nat)=j-↑(span (!b))-1194-↑(width u) by omega]

theorem Live.write (h : Live x j d v) (b : Bool) :
    Live (put x (j+519) b) j b v := by
  refine ⟨h.1.write b,h.2.congr ?_⟩
  intro i l
  rw [put,if_neg (by omega)]

theorem Live.physical (h : Live (frame x t) j d v) : Live (run x t) (j+↑t) d v := by
  have e : view (frame x t) j=view (run x t) (j+↑t) := by
    funext i
    rw [view,frame,view,show j+i+↑t=j+↑t+i by omega]
  obtain ⟨⟨s,g⟩,u⟩ := h
  rw [e] at g
  refine ⟨⟨s,g⟩,?_⟩
  suffices ∀ p : Nat, Cold (frame x t) j p v → Cold (run x t) (j+↑t) p v from this 531 u
  clear g u e
  induction v generalizing j with
  | nil => intros;trivial
  | cons b v ih =>
    intro p a
    rw [Cold] at a ⊢
    rw [show j+↑t-↑(span b)=j-↑(span b)+↑t by omega]
    refine ⟨fun i l => ?_,ih _ a.2⟩
    rw [show j-↑(span b)+↑t+↑i=j-↑(span b)+↑i+↑t by omega]
    exact a.1 i l

end Rule30.Grid.Revisit.PhaseCounter.Fold
