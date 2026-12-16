import Rule30.TrackPairReadControlWalkResult
import Rule30.TrackHeartbeatPulse

/-! Two fixed adjacent sites identify a start on the master orbit, even
when recording begins arbitrarily late. Both reference and candidate
are literal evolutions of the table header. No word length bound on
the input is supplied. The reference trace is external. -/
namespace Rule30.TrackPairRead.Station
open Rotor.Front.Pair.Compass
open Queue (panel body stop)
open Queue.Flare.Mill (slide slideRun)
open Pulse (Word)
open Four (stride)
set_option Elab.async false
set_option maxHeartbeats 2100000

def age (p : CTS.Program) (a : Nat) := stride p*(a+1)+1
def row (p : CTS.Program) (a : Nat) : Row :=
  slide (Ruler.frame (panel p).e.seed (age p a)) (age p a)
def code (p : CTS.Program) : Encoding where
  left := (Queue.code p).left
  right := (Queue.code p).right
  start w := (Queue.code p).start w-↑(Queue.stamp p w)
  data := (Queue.code p).data

theorem translation (p : CTS.Program) (w : Word) :
    (code p).row w=slide ((Queue.code p).row w) (Queue.stamp p w) := by
  funext i
  simp only [Encoding.row,code,slide,
    show (i<(Queue.code p).start w-↑(Queue.stamp p w))=
        (i+↑(Queue.stamp p w)<(Queue.code p).start w) by apply propext;omega,
    show i-((Queue.code p).start w-↑(Queue.stamp p w))=
        i+↑(Queue.stamp p w)-(Queue.code p).start w by omega,
    show (Queue.code p).start w-↑(Queue.stamp p w)-i=
        (Queue.code p).start w-(i+↑(Queue.stamp p w)) by omega]

theorem encoded (p : CTS.Program) (w : Word) : (code p).row w=row p (body w) := by
  rw [translation,Queue.encoded,Queue.prepared,Queue.stamp,Queue.formula,Nat.pow_zero,
    Nat.one_mul]
  rfl

theorem orbit (p : CTS.Program) (a t : Nat) (i : Int) :
    run (row p a) t i=run (panel p).e.seed (age p a+t) (i+2*↑(age p a)) := by
  rw [row,slideRun,slide]
  have h := congrFun (Ruler.add (panel p).e.seed (age p a) t) (i+↑(age p a)-↑t)
  simp only [Ruler.frame] at h
  rw [Int.sub_add_cancel,show i+↑(age p a)-↑t+↑(age p a+t)=i+2*↑(age p a) by omega] at h
  exact h.symm

theorem edge (p : CTS.Program) (a : Nat) : Center.Edge (row p a) (-3*↑(age p a)) := by
  have u := (panel p).e.start.after (age p a)
  change Center.Edge (run (panel p).e.seed (age p a)) (0-↑(age p a)) at u
  constructor
  · rw [row,slide,Ruler.frame,show -3*↑(age p a)+↑(age p a)+↑(age p a)=
        (0:Int)-↑(age p a) by omega]
    exact u.1
  intro i h
  rw [row,slide,Ruler.frame]
  exact u.2 _ (by omega)

theorem front {p : CTS.Program} {a t : Nat} (h : run (row p a) t 0=true) :
    age p a≤stride p+t := by
  have r : ∀i>stop p,(panel p).e.seed i=false := HeadSplit.above _ _
  have b := Control.stopBound p
  rw [orbit] at h
  have d := (Pulse.dark r (age p a+t)).2
  change stop p≤↑(stride p) at b
  by_cases k : stride p+t<age p a
  · have c := d (↑(age p a)-↑t) (by omega)
    rw [Ruler.frame,show (↑(age p a):Int)-↑t+↑(age p a+t)=0+2*↑(age p a) by omega,h] at c
    contradiction
  omega

theorem arrives {p : CTS.Program} {a s : Nat} (l : age p a≤s) :
    ∃t,s≤t ∧ t≤19*s ∧ run (row p a) t 0=true := by
  obtain ⟨t,h,u,b⟩ := TrackHeartbeat.bright (i:=0) (s:=s) (edge p a) (by omega)
  unfold TrackHeartbeat.stretch at u
  have z : 0<age p a := Nat.succ_pos _
  exact ⟨t,h,by omega,b⟩

def agree (x y : Row) (s : Nat) :=
  ∀t,s≤t → t<64*s → run x t 0=run y t 0 ∧ run x t 1=run y t 1

theorem west {p : CTS.Program} {a b s : Nat} (l : age p a≤20*s)
    (h : agree (row p a) (row p b) s) : age p b≥age p a := by
  let n := s+3*age p a
  have u : run (row p a) s ((1:Int)-1-↑n)=run (row p b) s ((1:Int)-1-↑n) := by
    apply Center.recover
    intro j d
    have g : 0<age p a := Nat.succ_pos _
    obtain ⟨x,y⟩ := h (s+j) (by omega) (by unfold n at d;omega)
    rw [←run_add,←run_add,show (1:Int)-1=0 by omega]
    exact ⟨y,x⟩
  by_cases f : age p b<age p a
  · have e := (edge p a).after s
    have g := (edge p b).after s
    rw [show (1:Int)-1-↑n= -3*↑(age p a)-↑s by unfold n;omega,
      e.1,g.2 _ (by omega)] at u
    contradiction
  omega

theorem identify (p : CTS.Program) (a b s : Nat) (l : age p a≤s) :
    agree (row p a) (row p b) s ↔ a=b := by
  constructor
  · intro h
    have u : stride p≤age p a :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<a+1)) (Nat.le_succ _)
    have g := Four.enough p
    obtain ⟨t,d,k,e⟩ := arrives l
    have v := front (((h t d (by omega)).1).symm.trans e)
    have x := west (by omega : age p a≤20*s) h
    have y := west (by omega : age p b≤20*s)
      (fun t l r => ⟨(h t l r).1.symm,(h t l r).2.symm⟩)
    have f : age p a=age p b := by omega
    rw [age,age,Nat.add_right_cancel_iff,Nat.mul_left_cancel_iff (by omega : 0<stride p)] at f
    omega
  rintro rfl
  exact fun _ _ _ => ⟨rfl,rfl⟩

end Rule30.TrackPairRead.Station
