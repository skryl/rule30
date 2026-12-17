import Rule30.PentaTollSwiftWakeGate
import Rule30.DoubleTapeRepeat

/-!
An uninterrupted stream on consecutive stationary sites. At site j,
slot k is the raw bit at tick j+k. It travels one site east on every
tick. The five-cell formula below shows precisely when changing that
one bit would also change slot k+2 at the very same site. A single
marker at site 3 guarantees such a gate in every short interval of
stations, separately for every slot. The run itself is never edited.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
open Rotor.Front.Pair.Compass.Pulse (dark)
set_option Elab.async false
set_option maxHeartbeats 1600000

def read (x : Row) (j k : Nat) := run x (j+k) (↑j)
def flip (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i
def gap (k : Nat) := (k+4)/2
def Mark (x : Row) := x 1=false ∧ x 2=false ∧ x 3=true ∧ Clear x 3

variable {x : Row} {j : Int}

theorem two (x : Row) (j : Int) :
    run x 2 j=(x (j-2) ^^ (!(x (j-1) ^^ x j) && (x (j+1) || x (j+2)))) := by
  have test : ∀ a b c d e : Bool,
      localRule (localRule a b c) (localRule b c d) (localRule c d e)=
        (a ^^ (!(b ^^ c) && (d || e))) := by decide +kernel
  change localRule (step x (j-1)) (step x j) (step x (j+1))=_
  rw [step,step,step,show j-1-1=j-2 by omega,Int.sub_add_cancel,Int.add_sub_cancel,
    show j+1+1=j+2 by omega,test]

theorem sent (x : Row) (j : Int) : run x 1 (j+1)=(x j ^^ (x (j+1) || x (j+2))) := by
  change localRule (x (j+1-1)) (x (j+1)) (x (j+1+1))=_
  rw [Int.add_sub_cancel,show j+1+1=j+2 by omega]
  rfl

theorem single (x : Row) (j : Int) : flip x j j≠x j ∧ ∀ i,i≠j → flip x j i=x i := by
  simp [flip]

theorem exactTest (x : Row) (j : Int) :
    run (flip x j) 2 j≠run x 2 j ↔ run x 1 (j+1)≠x j := by
  rw [two,two,sent]
  unfold flip
  rw [if_neg (by omega),if_neg (by omega),if_pos rfl,
    if_neg (by omega),if_neg (by omega)]
  exact (show ∀ a b c d : Bool,
    (a ^^ (!(b ^^ !c) && d))≠(a ^^ (!(b ^^ c) && d)) ↔ (c ^^ d)≠c by decide) _ _ _ _

theorem frame (x : Row) (j k : Nat) :
    read x j k=Ruler.frame x (j+k) (-↑k) := by
  rw [read,Ruler.frame,show -(↑k:Int)+↑(j+k:Nat)=↑j by omega]

theorem active (x : Row) (j k : Nat) :
    run (flip (run x (j+k)) j) 2 j≠read x j (k+2) ↔ read x (j+1) k≠read x j k := by
  rw [read,←Nat.add_assoc,run_add x (j+k) 2,exactTest,read,read,
    show j+1+k=j+k+1 by omega,run_add x (j+k) 1,Int.natCast_add,Int.natCast_one]

theorem feedback (x : Row) (j k : Nat) :
    read x (j+1) (k+2)=
      (read x j (k+2) ^^ (read x (j+1) (k+1) || read x (j+2) k)) := by
  rw [read,read,read,read,show j+1+(k+2)=j+(k+2)+1 by omega,
    show j+1+(k+1)=j+(k+2) by omega,show j+2+k=j+(k+2) by omega,
    run_add x (j+(k+2)) 1,Int.natCast_add,Int.natCast_one,Int.natCast_add,
    show ((2:Nat):Int)=2 by decide,sent]

theorem marker (h : Mark x) (t : Nat) : Ruler.frame x t 3=true :=
  (dark h.2.2.2 t).1.trans h.2.2.1

/-- A constant run on one ray forces a whole interval to its east
to have started at zero. -/
theorem zeros (x : Row) (j : Int) (t n : Nat)
    (h : ∀ u,t≤u → u<t+n → Ruler.frame x (u+1) j=Ruler.frame x u j)
    (i : Int) (l : j<i) (v : i≤j+2*(n:Int)) : Ruler.frame x t i=false := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have clear (u : Nat) (a : t≤u) (b : u≤t+n) :
        Ruler.frame x u (j+1)=false ∧ Ruler.frame x u (j+2)=false := by
      have d := h u a (by omega)
      rw [tick,control] at d
      exact (show ∀ p q r : Bool,(p ^^ (q || r))=p → q=false ∧ r=false by decide)
        _ _ _ d
    by_cases e : i=j+1
    · rw [e];exact (clear t (by omega) (by omega)).1
    by_cases f : i=j+2
    · rw [f];exact (clear t (by omega) (by omega)).2
    refine ih (j+2) (fun u a b => ?_) (by omega) (by omega)
    rw [(clear _ (by omega) (by omega)).2,(clear _ a (by omega)).2]

theorem gate (h : Mark x) (k s : Nat) :
    ∃ j,s≤j ∧ j<s+gap k ∧ read x (j+1) k≠read x j k ∧
      run (flip (run x (j+k)) j) 2 j≠read x j (k+2) := by
  apply Classical.byContradiction
  intro no
  have e (u : Nat) (a : s+k≤u) (b : u<s+k+gap k) :
      Ruler.frame x (u+1) (-↑k)=Ruler.frame x u (-↑k) := by
    apply Classical.byContradiction
    intro d
    have p : read x (u-k+1) k≠read x (u-k) k := by
      rw [frame,frame,show u-k+1+k=u+1 by omega,show u-k+k=u by omega]
      exact d
    exact no ⟨u-k,by omega,by omega,p,(active _ _ _).mpr p⟩
  have a := zeros x (-↑k) (s+k) (gap k) e 3 (by omega) (by unfold gap;omega)
  rw [marker h] at a
  contradiction

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
