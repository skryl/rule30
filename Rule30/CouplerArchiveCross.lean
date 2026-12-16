import Rule30.CouplerArchiveWarm
import Rule30.CouplerArchiveRoute

/-! A common detector and a common initial exterior phase for a
pair of different record ages. -/
namespace Rule30.Coupler.Archive.Socket
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open QueueVeto.FuseLine (First pulse)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option Elab.async false

variable {x y z p : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c d e f : Bool}

def ear (r s t : Nat) : Int :=
  -56+39*(total r t:Int)-143*((39*↑(total r t)+33*max (total r t:Int) (total s t:Int))/143+1)

theorem safe (h : r%11=s%11) (t : Nat) :
    Safe (ear r s t) (total r t) ∧ Safe (ear r s t) (total s t) := by
  unfold Safe ear total span count
  constructor <;> constructor <;> omega

def fork (x : Row) (r s t : Nat) :=
  Shared (frame x r) (frame x s) t ∧ TraceAt x r (-1) t≠TraceAt x s (-1) t

theorem atFirst (h : Ready x a b c) (o : r<s) :
    ∃t≤horizon (-1) (s-r),fork x r s t := by
  obtain ⟨t,l,f⟩ := responds h (by decide : (-1:Int)<0) o
  have w (j : Int) (v : j<0) : frame x r j=frame x s j := by
    rw [(alive h r).1 j v,(alive h s).1 j v]
  have q (n : Nat) (u : ∃i≤n,TraceAt x r (-1) i≠TraceAt x s (-1) i) :
      ∃i≤n,fork x r s i := by
    induction n with
    | zero =>
      obtain ⟨i,z,k⟩ := u
      exact ⟨i,z,⟨w,fun _ g=>by omega⟩,k⟩
    | succ n ih =>
      by_cases d : ∃i≤n,TraceAt x r (-1) i≠TraceAt x s (-1) i
      · obtain ⟨i,m,z⟩ := ih d
        exact ⟨i,by omega,z⟩
      obtain ⟨i,m,z⟩ := u
      exact ⟨i,m,⟨w,fun j g=>Classical.byContradiction (fun e=>d ⟨j,by omega,e⟩)⟩,z⟩
  exact q _ ⟨t,l,f⟩

theorem distant (h : Ready x a b c) (k w : Nat) :
    ∃r s t,k≤r ∧ r<s ∧ s≤k+11*2^w ∧ r%11=s%11 ∧
    (∀j<↑w,frame x r j=frame x s j) ∧ w<t ∧ t≤horizon (-1) (s-r) ∧ fork x r s t := by
  obtain ⟨u,v,l,g,z⟩ := Cascade.duplicate (2^w)
    (fun i=>word (frame x (k+11*i)) 0 w) (fun _=>Center.Reverse.short ..)
  let r := k+11*u
  let s := k+11*v
  have o : r<s := by unfold r s;omega
  have m (j : Int) (d : j<↑w) : frame x r j=frame x s j := by
    by_cases q : j<0
    · rw [(alive h r).1 j q,(alive h s).1 j q]
    simpa using inside (i:=j) z (by omega) d
  obtain ⟨t,d,q⟩ := atFirst h o
  have p : w<t := by
    by_cases l : w<t
    · exact l
    exact (q.2 (light_cone (fun j _ y=>m j (by omega)))).elim
  exact ⟨r,s,t,by unfold r;omega,o,by unfold s;omega,by unfold r s;omega,m,p,d,q⟩

def board (x z : Row) (n t : Nat) (i : Int) := view (warm x (reader z t) n) i

theorem heard (h : Shared z (frame x n) t) (g : Safe i (total n t)) :
    alarm (board x z n t i) ↔ TraceAt x n (-1) t=true :=
  outcome (measured h) g

theorem crossed (h : fork x r s t) (g : r%11=s%11) :
    let z := frame x r
    let i := ear r s t
    alarm (board x z r t i) ↔ ¬alarm (board x z s t i) := by
  dsimp only
  rw [heard (self _ _) (safe g t).1,heard h.1 (safe g t).2]
  exact (show ∀a b : Bool,a≠b → (a=true ↔ ¬b=true) by decide) _ _ h.2

end Rule30.Coupler.Archive.Socket
