import Rule30.CanalBallotGateCycle

/-! Re-read the complete ninth tape at every successive Canal
station. All stations use one fixed three-cell view. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate.Tag

open Meter.Thirteen
open Meter.Thirteen.Cycle (slot)
open Poll (post)

def stream (d : Int) (a b u v : Bool) := path (board d a b) d u v
def relay (x : Row) (j : Int) := slot (!x (j+1)) (x j) ++ [x (j-1)]

variable {a b u v : Bool} {d : Int} {i k t : Nat}
set_option Elab.async false

theorem dark (d : Int) (e : result a b u v=false) (k t : Nat) :
    Lower (stream d a b u v t) (d-41*↑k) (11+k+t) := by
  induction t with
  | zero =>
    apply Fork.westward (x:=board d a b)
    intro i
    rw [board,if_neg (by omega),if_neg (by omega),Poll.seaLower]
  | succ t ih =>
    have q := ih.next (Gate.quiet d e k t)
    intro i
    rw [stream,pathStep _ _ _ _ _ _ (by omega),←Nat.add_assoc]
    exact q i

theorem delivered (d : Int) (a b u v : Bool) (k : Nat) :
    Lower (stream d a b u v (221+129*k)) (d-41*↑k) 11 ∧
    stream d a b u v (221+129*k) (d-41*↑k+1)=result a b u v := by
  cases e : result a b u v with
  | true =>
    have q := ((ready d a b).arrive e k).2
    exact ⟨q.1,q.now.2⟩
  | false =>
    have r := (dark d e k (221+129*k)).phase (u:=11) (by omega)
    exact ⟨r,Bool.eq_false_iff.mpr (fun q => Gate.quiet d e k _ ⟨r.current,q⟩)⟩

theorem copy (d : Int) (a b u v : Bool) (k : Nat) :
    relay (stream d a b u v (221+129*k)) (d-41*↑k) =
      (Cycle.current (choice a b (u ^^ v)) 9).tape := by
  obtain ⟨h,g⟩ := delivered d a b u v k
  have r : stream d a b u v (221+129*k) (d-41*↑k-1)=true := h 1
  rw [relay,g,h.current,r]
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

theorem transfer (n : Nat) (a b u v : Bool) (k : Nat) :
    relay (stream (post n) a b u v (221+129*k)) (post n-41*↑k) =
      read n (stream (post n) a b u v) 9 :=
  (copy _ _ _ _ _ _).trans ((readNine (ready _ _ _) u v).symm)

def entry (n : Nat) := 16+129*n

theorem terminal (n : Nat) (e : result a b u v=true) :
    let y := stream (post n) a b u v
    Cycle.one (y (offset n+20))=[false] ∧
    Cycle.Miss y (offset n+21) := by
  obtain ⟨g,p⟩ := (ready (post n) a b).arrive e (13*n)
  rw [show post n-41*↑(13*n:Nat)=0 by unfold post;omega,
    show 221+129*(13*n)=Cycle.date (entry n)+5 by unfold Cycle.date entry;omega] at g p
  have h := Cycle.fromZero (j:=entry n) (y:=stream (post n) a b u v)
    (fun i l => (ready (post n) a b).clock (t:=i) (fun k s => g.2 k (by omega)) 3)
    ⟨p.1,p.now.2⟩ (resumeAt _ _ _ _ (by unfold Cycle.date entry;omega))
  rw [show Cycle.date (entry n)+12=offset n+20 by unfold Cycle.date entry offset;omega,
    show Cycle.date (entry n)+13=offset n+21 by unfold Cycle.date entry offset;omega] at h
  exact ⟨h.2.1,h.2.2.2⟩

theorem silent (n : Nat) (e : result a b u v=false) (t : Nat) :
    Lower (stream (post n) a b u v t) 0 (11+t) ∧
    ¬hit (stream (post n) a b u v t) 0 ∧ ¬Cycle.alarm (stream (post n) a b u v) t := by
  have q (i : Nat) := Gate.quiet (post n) e (13*n) i
  simp only [show post n-41*↑(13*n:Nat)=0 by unfold post;omega] at q
  have h (i : Nat) : Lower (stream (post n) a b u v i) 0 (11+i) :=
    (ready _ _ _).clock (fun k _ => q k)
  exact ⟨h t,q t,Cycle.dormant (fun i _ => h i 3)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate.Tag
