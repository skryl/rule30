import Rule30.WatchRelayStage

/-!
A finite train of stages on a single orbit. The word returned by
each receiver is exactly the input of the next speed selection.
-/
namespace Rule30.Watched.Control.Fifteen.Relay

open Store FeedRail

def length : List Stage → Nat
  | [] => 0
  | s::ss => s.width+length ss

def cost : List Stage → Nat
  | [] => 0
  | s::ss => s.duration+cost ss

def compile : List Stage → Rail → Rail
  | [],p => p
  | s::ss,p => s.rail (compile ss p)

def finalWord : List Stage → Nat → Nat
  | [],w => w
  | s::ss,w => finalWord ss (s.result w)

def evaluate : List Stage → Bool → Bool
  | [],q => q
  | s::ss,q => evaluate ss (s.compute q)

def start (ss : List Stage) (p : Rail) (w : Nat) :=
  shift (length ss) (build (compile ss p) (w <<< 1))

variable {w : Nat} {q : Bool}

theorem origin (p : Rail) (w : Nat) : start [] p w=build p (w <<< 1) := shift_zero _

theorem start_cons (s : Stage) (ss : List Stage) (p : Rail) (w : Nat) :
    start (s::ss) p w=shift (length ss) (s.launch (compile ss p) w) := by
  rw [start,length,shifts]
  rfl

theorem next (h : Held w q) (s : Stage) (ss : List Stage) (p : Rail) :
    Held (s.result w) (s.compute q) ∧
    run (start (s::ss) p w) s.duration=start ss p (s.result w) := by
  obtain ⟨a,b⟩ := s.finish (compile ss p) h
  rw [start_cons,moved,b.eq]
  exact ⟨a,rfl⟩

theorem execute (h : Held w q) (xs ys : List Stage) (p : Rail) :
    Held (finalWord xs w) (evaluate xs q) ∧
    run (start (xs++ys) p w) (cost xs)=start ys p (finalWord xs w) := by
  induction xs generalizing q w with
  | nil => exact ⟨h,rfl⟩
  | cons s xs ih =>
    obtain ⟨u,v⟩ := next h s (xs++ys) p
    rw [List.cons_append,cost,run_add,v]
    exact ih u

theorem completes (h : Held w q) (ss : List Stage) (p : Rail) :
    Held (finalWord ss w) (evaluate ss q) ∧
    run (start ss p w) (cost ss)=build p (finalWord ss w <<< 1) := by
  have z := execute h ss [] p
  rw [List.append_nil,origin] at z
  exact z

theorem ports (h : Held w q) (xs ys : List Stage) (s : Stage) (p : Rail) :
    let z := start (xs++s::ys) p w
    let t := cost xs
    let d : Int := ↑(length ys)
    let x := d+↑s.width
    let u := run z t
    let v := run z (t+s.cut)
    let y := run z (t+s.duration)
    u x=(!s.bit) ∧ u (x+1)=false ∧ u (x+2)=evaluate xs q ∧
    v (d+3)=(u (x+2) && !u x) ∧ v (d+5)=(!v (d+3)) ∧ y (d+2)=v (d+5) := by
  obtain ⟨b,c⟩ := execute h xs (s::ys) p
  obtain ⟨e,f,g,i,j,k⟩ := s.fields (compile ys p) b
  dsimp only
  rw [run_add,run_add,c,start_cons,moved,moved]
  simp only [shift,Int.add_assoc,Int.add_sub_cancel,
    show ∀ r : Int, ↑(length ys)+r-↑(length ys)=r by intro;omega]
  rw [e,f,g,i,j,k]
  simp [Stage.compute]

def reach : List Stage → Nat
  | [] => 0
  | s::ss => s.width+(span s.trace+reach ss)

theorem fixed {p : Rail} {a : Nat} (h : Ground p a) (ss : List Stage) :
    Ground (compile ss p) (reach ss+a) := by
  induction ss with
  | nil => rw [reach,Nat.zero_add,compile];exact h
  | cons s ss ih =>
    rw [compile,Stage.rail,reach,Nat.add_assoc,Nat.add_assoc]
    exact (ih.pulses _ s.length_even).prepend _ _

theorem breadth (ss : List Stage) : reach ss=length ss+31*(cost ss/2) ∧ cost ss%6=0 := by
  induction ss with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    rw [reach,length,cost,span,s.length,Stage.duration,Stage.cut];omega

end Rule30.Watched.Control.Fifteen.Relay
