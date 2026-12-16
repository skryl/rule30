import Rule30.DrumPitchShadowTape

/-! One Rule 30 orbit supports all scheduled pulses. Eventually periodic delays and controls give a common ultimately periodic western exterior. -/
namespace Rule30.DrumPitch.Carry.Shadow
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Rotor.Front.Pulse (eventuallyRepeats half_period)

def issueAt (n : Nat) (w : Delay) (j k : Nat) (r : Bool) := beginAt n w j+(5*k+col r)
def waitingAt (n : Nat) (w : Delay) (j u : Nat) := beginAt n w j+blocks n*(u+1)

theorem location (p : Policy) (w : Delay) (n : Nat) (q b : Bool) (tail : Row) (k : Nat) :
    stage (row p w n q b tail) k=stepBy (base p w n q b tail) k := by
  funext i
  rw [stage,row,shifted,stepBy,frame]
  congr 1 <;> omega

theorem stage_add (x : Row) (k d : Nat) : stage x (k+d)=stepBy (stage x k) d := by
  funext i
  rw [stepBy,frame,translated x k,stage,shifted,← run_add]
  congr 1 <;> omega

variable {p : Policy} {w : Delay} {n j u : Nat} {q b : Bool} {x : Row}

theorem Fresh.left (h : Fresh p w n j x q b) (i : Int) (hi : i<0) : x i=west p w n j i :=
  (h (-i).toNat).tape i (by have z := enough p w n j (-i).toNat;omega) hi

theorem Fresh.entrance (h : Fresh p w n j x q b) :
    Held x (routeWord n (w j) (p j).1 (p j).2++[]) 20 (feed q b) := h 1

theorem Fresh.next (h : Fresh p w n j x q b) :
    Fresh p w n (j+1) (stepBy x (length n (w j))) (update (p j).2 q b) (bit (p j).1 q b) := by
  intro m
  have z := h (m+1)
  rw [tape] at z
  exact delivery z

theorem Fresh.epoch (h : Fresh p w n 0 x q b) (i : Nat) :
    Fresh p w n i (stepBy x (beginAt n w i)) (state p q b i).1 (state p q b i).2 := by
  induction i with
  | zero => rw [beginAt,index,Nat.mul_zero,stepBy_zero];exact h
  | succ i ih => rw [grows,stepBy_add];exact ih.next

theorem Fresh.before (h : Fresh p w n j x q b) :
    ∃ys,Held x (plain (5*(n+1))++ys) 20 (feed q b) := by
  have z := h.entrance
  rw [routeWord,launch,List.append_assoc,List.append_assoc] at z
  exact ⟨_,z⟩

theorem Fresh.waiting (h : Fresh p w n j x q b) (l : u≤w j) :
    Held (stepBy x (blocks n*(u+1))) (landing n (target (p j).1 (p j).2) (w j-u)++[])
      20 (token (target (p j).1 (p j).2) (capture (p j).1 (p j).2 q b)) := by
  have z := h.entrance
  rw [routeWord,List.append_assoc] at z
  have a := inside (collect z) l
  rw [← stepBy_add,Nat.add_comm,← Nat.mul_succ] at a
  exact a

theorem epoch (p : Policy) (w : Delay) (n : Nat) (q b : Bool) (tail : Row) (j : Nat) :
    Fresh p w n j (stage (row p w n q b tail) (beginAt n w j))
      (state p q b j).1 (state p q b j).2 := by
  rw [location]
  exact (ready p w n q b tail).epoch j

theorem periodic (p : Policy) (w : Delay) (n : Nat) (q b : Bool) (tail : Row)
    (a d : Nat) (hd : 0<d) (cycle : ∀j,a≤j → p (j+d)=p j ∧ w (j+d)=w j) :
    eventuallyRepeats (row p w n q b tail) := by
  have same (j m : Nat) (l : a≤j) : tape p w n (j+d) m=tape p w n j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [tape,tape,(cycle j l).1,(cycle j l).2,show j+d+1=j+1+d by omega,ih _ (by omega)]
  have pos : beginAt n w a<beginAt n w (a+d) := by
    clear same cycle
    induction d with
    | zero => omega
    | succ d ih =>
      rw [← Nat.add_assoc,grows]
      have := positive n (w (a+d))
      by_cases t : d=0
      · subst d;rw [Nat.add_zero];exact Nat.lt_add_of_pos_right (positive _ _)
      have := ih (by omega)
      omega
  let diff := beginAt n w (a+d)-beginAt n w a
  apply half_period (39*beginAt n w (a+d)) (39*beginAt n w a) (57*diff)
    (-12-57*(beginAt n w (a+d):Int)) (by unfold diff;omega)
  intro i l
  let j := i+12+57*(beginAt n w (a+d):Int)
  have neg : j<0 := by unfold j;omega
  have u := (epoch p w n q b tail (a+d)).left j neg
  have v := (epoch p w n q b tail a).left j neg
  rw [stage,west,same a _ (Nat.le_refl _)] at u
  rw [stage,west] at v
  rw [Ruler.frame,Ruler.frame,
    show i+↑(39*beginAt n w (a+d):Nat)=j-12-18*(beginAt n w (a+d):Int) by unfold j;omega,
    show i+↑(57*diff:Nat)+↑(39*beginAt n w a:Nat)=j-12-18*(beginAt n w a:Int) by unfold j diff;omega]
  exact u.trans v.symm

end Rule30.DrumPitch.Carry.Shadow
