import Rule30.GridRevisitPhaseDelayOrbit

/-!
A delayed one-cell request. Wait any number of 24820-tick periods
before raising the moving request pin. The wait adds to the selected
table address. The station stays fixed and still recognizes the
first report without reading a clock. The request is an explicit
one-cell intervention, separate from the autonomous query theorem.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
open HiddenFollow
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open HiddenTile.Fir (view view_run)
open Ruler (frame)
open Unary (Program)
open Pair (Bits Initial)
open Scan (Mark site stamp)

def empty : Bits := fun _ => false
def single (k : Nat) := Pair.replace empty k true
def waitFor (m : Nat) := 24820*m
def latency (k m : Nat) := request k+74840*m
def issue (g : Bits) (v : Program) (k m : Nat) :=
  put (run (board empty g v) (waitFor m)) (pin k+↑(waitFor m)) true

variable {g : Bits} {k : Nat}

theorem selected (h : g k=true) : Initial (single k) g k := by
  constructor
  · simp [single,Pair.replace,h]
  intro i l
  simp [single,Pair.replace,empty,show i≠k by omega]

theorem returned (g : Bits) (v : Program) (m : Nat) :
    frame (board empty g v) (waitFor m)=board empty g v := by
  rw [show waitFor m=34*(730*m) by unfold waitFor;omega]
  exact idle_board (fun _ => rfl) _ _

theorem translated (g : Bits) (v : Program) (k m : Nat) :
    view (issue g v k m) (waitFor m)=board (single k) g v := by
  have h := edit empty g v k true
  rw [single,←h]
  funext i
  have w := congrFun (returned g v m) i
  rw [frame,Int.add_comm] at w
  rw [view,issue,put,w,put]
  split <;> split <;> first | omega | rfl

theorem response (g : Bits) (v : Program) (k m t : Nat) (i : Int) :
    run (issue g v k m) t i=run (row (single k) g v) (2+t) (i-↑(waitFor m)) := by
  have h := congrFun (congrArg (fun x => run x t) (translated g v k m)) (i-↑(waitFor m))
  dsimp only at h
  rw [view_run,view,show (waitFor m:Int)+(i-↑(waitFor m))=i by omega,board,←run_add] at h
  exact h

theorem absent (h : g k=false) (v : Program) (m : Nat) : ¬Query.Signal (issue g v k m) := by
  have z : ∀i,(single k i && g i)=false := by
    intro i
    by_cases e : i=k <;> simp [single,Pair.replace,empty,e,h]
  have p := idle_board z v (730*m)
  rw [show 34*(730*m)=waitFor m by unfold waitFor;omega] at p
  have e : issue g v k m=run (board (single k) g v) (waitFor m) := by
    funext i
    have u := congrFun (translated g v k m) (i-↑(waitFor m))
    have w := congrFun p (i-↑(waitFor m))
    rw [frame,Int.sub_add_cancel] at w
    rw [view,show (waitFor m:Int)+(i-↑(waitFor m))=i by omega] at u
    exact u.trans w.symm
  rw [e]
  rintro ⟨t,d,r⟩
  rw [←run_add] at r
  obtain ⟨j,b⟩ := (decision _ _ _).mp ⟨_,_,r⟩
  rw [z j] at b
  contradiction

theorem compare (g : Bits) (v : Program) (k m t : Nat) (e : Bool) :
    Mark (run (issue g v k m) t) (-175) e ↔
    Mark (run (row (single k) g v) (2+t)) (0+site (10*m)) e := by
  have h (i : Nat) : run (issue g v k m) t (-175+↑i)=
      run (row (single k) g v) (2+t) (0+site (10*m)+↑i) := by
    rw [response,show (-175:Int)+↑i-↑(waitFor m)=0+site (10*m)+↑i by unfold waitFor site;omega]
  exact ⟨fun g i l => (h i).symm.trans (g i l),fun g i l => (h i).trans (g i l)⟩

theorem late (h : g k=true) (d : Bits) (u : Program) (m : Nat) :
    let x := issue g (memory d u) k m
    let t := latency k m
    (∀i,i<t → ∀e,¬Mark (run x i) (-175) e) ∧
    (∀e,Mark (run x t) (-175) e ↔ e=d (k+m)) ∧
    ∀n,run x (t+74840*n) (-175-24820*↑n)=d (k+m+n) ∧
      run x (t+74840*n+3742) (-1416-24820*↑n)=(u (k+m+n)).apply (d (k+m+n)) := by
  have e := active (selected h) (memory d u)
  have s : 2+latency k m=stamp (address k) (10*m) := by
    unfold latency stamp
    rw [←date]
    omega
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i l y r
    exact e.no_mark (n:=10*m) (t:=2+i) (by omega) y ((compare _ _ _ _ i y).mp r)
  · intro b
    rw [compare,s,e.report,show address k+10*m=address (k+m) by unfold address;omega,
      memory,Jump.entry _ _ _ (by unfold address;omega),(stored d u (k+m)).1]
  intro n
  have r := Jump.stream e (by unfold address;omega) (10*(m+n))
  rw [show address k+10*(m+n)=address (k+m+n) by unfold address;omega,
    (stored d u (k+m+n)).1,(stored d u (k+m+n)).2] at r
  unfold stamp at s
  rw [response,response,show 2+(latency k m+74840*n)=time (address k)+7484*(10*(m+n)) by omega,
    show 2+(latency k m+74840*n+3742)=time (address k)+7484*(10*(m+n))+3742 by omega,
    show (-175:Int)-24820*↑n-↑(waitFor m)= -175-2482*↑(10*(m+n):Nat) by unfold waitFor;omega,
    show (-1416:Int)-24820*↑n-↑(waitFor m)= -1416-2482*↑(10*(m+n):Nat) by unfold waitFor;omega]
  exact r

end Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
