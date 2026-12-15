import Rule30.HiddenTileCedarCycle

/-! Both occupied contacts control future raw commands. The edits
are alternatives applied to an ordinary orbit, never part of the
installation. -/
namespace Rule30.HiddenTile.Cedar
open Fir (view view_run view_history Output)
open Spruce (Window reader)
open Alder (change)
open Birch (At)

def editedRun (x : Row) (k d r : Nat) := change x (startTime k+d) (pose k+↑r)
def editedTape (x : Row) (k d r m : Nat) :=
  view (view (editedRun x k d r (startTime m)) (pose m)) 709

def Reset (x : Row) (f : Feed) (n k d r : Nat) :=
  Aligned (view (editedRun x k d r (elapsed (k+1))) (-8688*↑(k+1))) f (n+k+1) false

variable {x : Row} {f : Feed} {s : Bool} {k n d r : Nat}

theorem reset (q : Output (Reed.history (stage x k) d r 4323)
    false (view (view (supply f (n+k+1)) 8688) (0-8689))) :
    Reset x f n k d r := by
  rw [stage,view_history,←Alder.resume] at q
  rw [Reset,editedRun,show elapsed (k+1)=startTime k+4323 by unfold startTime elapsed;omega]
  constructor
  · have g := q.1
    simpa only [view,show pose k+1= -8688*↑(k+1) by unfold pose;omega,
      Int.add_zero] using g
  intro i l
  have p := q.2 (i+1) (by omega)
  simpa only [view,show pose k+(i+1)= -8688*↑(k+1)+i by unfold pose;omega,
    show (8688:Int)+(0-8689+(i+1))=i by omega] using p

theorem Aligned.active (g : Aligned x f n s) (e : evolve f n s (k+1)=true) :
    At reader (Cedar.tape x k) 0 0 [] 0 29 ∧ At reader (Cedar.tape x k) 49 3 [] 98 122 ∧
    Reset x f n k 0 738 ∧ Reset x f n k 98 831 := by
  have p := g.ready k
  rw [e] at p
  exact ⟨p.window.writerSite,p.window.childSite,reset p.writer,reset p.child⟩

theorem Reset.future (g : Reset x f n k d r) (l : d≤4323) (m : Nat) :
    Window (editedTape x k d r (k+1+m)) (evolve f (n+k+1) false (m+1)) := by
  have q := Aligned.tape g m
  rw [tape,stage,view_run,editedRun,←Pine.afterEdit _ _ _ (by unfold startTime elapsed;omega),
    show elapsed (k+1)+startTime m=startTime (k+1+m) by unfold startTime elapsed;omega] at q
  have v (z : Row) : view (view z (-8688*↑(k+1))) (pose m)=view z (pose (k+1+m)) := by
    funext i
    rw [view,view,view]
    congr 1;unfold pose;omega
  rw [v] at q
  exact q

theorem Reset.cold (g : Reset x hold n k d r) (l : d≤4323) (m : Nat) :
    Window (editedTape x k d r (k+1+m)) false := by
  have p := g.future l m
  rwa [stay] at p

theorem consumed (g : Aligned x hold 0 true) (k : Nat) :
    At reader (tape x k) 0 0 [] 0 29 ∧ At reader (tape x k) 49 3 [] 98 122 ∧
    ∀m,Window (tape x (k+1+m)) true ∧
      Window (editedTape x k 0 738 (k+1+m)) false ∧
      Window (editedTape x k 98 831 (k+1+m)) false := by
  obtain ⟨a,b,c,e⟩ := g.active (k:=k) (stay ..)
  exact ⟨a,b,fun m => ⟨g.holds _,c.cold (by decide) m,e.cold (by decide) m⟩⟩

theorem changes (g : Aligned x hold 0 true) (k m : Nat) :
    occupied (tape x (k+1+m)) ∧
    ¬occupied (editedTape x k 0 738 (k+1+m)) ∧
    ¬occupied (editedTape x k 98 831 (k+1+m)) := by
  obtain ⟨a,b,c⟩ := (consumed g k).2.2 m
  rw [(transcript a 0).2.2.2.2.2,(transcript b 0).2.2.2.2.2,
    (transcript c 0).2.2.2.2.2]
  decide

theorem interrupted (g : Aligned x toggle 0 s) (e : evolve toggle 0 s (k+1)=true)
    (m : Nat) :
    Window (editedTape x k 0 738 (k+1+m)) (decide (m%2=0)) ∧
    Window (editedTape x k 98 831 (k+1+m)) (decide (m%2=0)) := by
  obtain ⟨_,_,a,b⟩ := g.active e
  have q := a.future (by decide) m
  have r := b.future (by decide) m
  have u : decide ((m+1)%2=1)=decide (m%2=0) := by
    by_cases h : m%2=0
    · rw [decide_eq_true h,decide_eq_true (by omega)]
    rw [decide_eq_false h,decide_eq_false (by omega)]
  rw [phase,Bool.false_xor,u] at q r
  exact ⟨q,r⟩

end Rule30.HiddenTile.Cedar
