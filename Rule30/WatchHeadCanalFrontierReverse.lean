import Rule30.WatchHeadCanalFrontierCone

/-!
Index a ray by its distance d west of b. In the moving coordinates
one step is left permutive in d. Inverting a strip therefore needs
just two bits at its eastern boundary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
open Ruler (frame)
open Watched.Control (Pair push)

def read (x : Row) (b : Int) (t d : Nat) := frame x t (b-↑d)
def pair (x : Row) (b : Int) (t d : Nat) : Pair :=
  (frame x t (b-↑d+1),frame x t (b-↑d+2))

def ref (s d : Nat) := ground 0 (493*s+d)
def model (s d : Nat) := field 0 (493*s+d+492)

theorem reverse (x : Row) (b : Int) (t d : Nat) :
    pair x b t (d+1)=push (read x b (t+1) d) (pair x b t d) := by
  have cancel : ∀ a b c : Bool, localRule (localRule a b c) b c=a := by decide
  simp only [pair,push,read,frame,run,Rule30.step,
    show b-↑(d+1:Nat)+1+↑t=b-↑d+↑t by omega,
    show b-↑(d+1:Nat)+2+↑t=b-↑d+1+↑t by omega,
    show b-↑d+1+↑t-1=b-↑d+↑t by omega,
    show b-↑d+1+↑t+1=b-↑d+2+↑t by omega,
    show b-↑d+↑(t+1:Nat)=b-↑d+1+↑t by omega,cancel]

theorem before (s d : Nat) :
    model s (d+1)=push (ref s d) (model s d) := by
  have e := skew 0 (493*s+d+492)
  rw [show 493*s+d+492+41=493*s+d+533 by omega] at e
  have a : ground (0+1) (493*s+d+492) = ref s d := by
    rw [ground,←e,field,periodic]
    rfl
  rw [model,show 493*s+(d+1)+492=493*s+d+492+1 by omega,back,a]
  rfl

theorem output (x : Row) (b : Int) (t d : Nat) :
    (pair x b t (d+1)).1=read x b t d := by
  rw [pair,show b-↑(d+1:Nat)+1=b-↑d by omega]
  rfl

theorem origin (s d : Nat) :
    (model s (d+1)).1=ref (s+1) d := by
  rw [model,ref,show 493*s+(d+1)+492=493*(s+1)+d by omega]
  rfl

theorem opposite (a b : Bool) (r : Pair) (n : a≠b) :
    (push a r).1≠(push b r).1 := by
  obtain ⟨i,j⟩ := r
  cases a <;> cases b <;> cases i <;> cases j <;> first | contradiction | decide

def scan (r : Pair) (i : Nat) : Nat → Pair
  | 0 => r
  | n+1 => push (ground 0 (i+n)) (scan r i n)

def resets (i n : Nat) :=
  let r := scan (false,false) i n
  r==scan (false,true) i n && r==scan (true,false) i n && r==scan (true,true) i n

theorem resets.eq {i n : Nat} (h : resets i n=true) (a b : Pair) :
    scan a i n = scan b i n := by
  simp only [resets,Bool.and_eq_true,beq_iff_eq] at h
  have q (c : Pair) : scan (false,false) i n=scan c i n := by
    rcases c with ⟨x,y⟩
    cases x <;> cases y
    · rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  exact (q a).symm.trans (q b)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
