import Rule30.SuccinctComplexDigits
import Rule30.SuccinctComplexBank

/-!
The address circuit carries one value per state, starting from the
output predicate and precomposing it with each table. This reads
outer digits first while implementing low-first function composition.
-/
namespace Rule30.Succinct.Complex.Nor.Mux
open Complexity.Packed
set_option maxHeartbeats 3500000
set_option Elab.async false
variable {σ : Type} [DecidableEq σ]

abbrev Bus (σ : Type) := Option σ → Nat

def drive (ss : List (Option σ)) (s : List σ) (k : Nat) :
    List (Low.Layer σ) → Nat → Nat → Bus σ → Program
  | [], i, n, bus => tree k i n (fun v => bus (lookup (Binary.fill (2^k) s) v))
  | g::gs, i, n, bus =>
    bank 4 i (fun x v => bus (shift g v x)) n ss ++
    drive ss s k gs (i+4) (n+ss.length*width 4) (port 4 n ss)

def steps (a k r : Nat) := r*(a*width 4)+width k

theorem driveSize (ss : List (Option σ)) (s : List σ) (k : Nat)
    (gs : List (Low.Layer σ)) (i n : Nat) (bus : Bus σ) :
    (drive ss s k gs i n bus).length=steps ss.length k gs.length := by
  induction gs generalizing i n bus with
  | nil => rw [drive,size,steps,List.length_nil,Nat.zero_mul,Nat.zero_add]
  | cons g gs ih =>
    rw [drive,List.length_append,bankSize,ih,List.length_cons,steps,steps,
      Nat.succ_mul gs.length]
    omega

theorem respond (ss : List (Option σ)) (fullSet : ∀x,x∈ss) (s : List σ) (k : Nat)
    (gs : List (Low.Layer σ)) (i : Nat) (bus : Bus σ) (f : Option σ → Bool)
    (h v : List Bool) (e : Reads h i v) (l : v.length=depth k gs)
    (ready : ∀x,HoldsAt h (bus x) (f x)) :
    read (visit (drive ss s k gs i h.length bus) h)
      (h.length+steps ss.length k gs.length-1)=f (follow s k gs v) := by
  induction gs generalizing i bus f h v with
  | nil =>
    have a : v.length=k := by simpa [depth] using l
    let w : Wires := fun y => bus (lookup (Binary.fill (2^k) s) y)
    have b : HoldsAt h (w v) (f (follow s k [] v)) := ready _
    have t := output h v i w e b.1
    rw [a,endAt] at t
    rw [drive,steps,List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact t.trans b.2
  | cons g gs ih =>
    have c : v.length=4+depth k gs := by
      unfold depth at *
      rw [List.length_cons] at l
      omega
    have a : (v.take 4).length=4 := by rw [List.length_take,Nat.min_eq_left (by omega)]
    have b : (v.drop 4).length=depth k gs := by rw [List.length_drop];omega
    have p := (cut (h:=h) (v.take 4) (v.drop 4) i).mp (by rw [List.take_append_drop];exact e)
    rw [a] at p
    let w := fun (x : Option σ) y => bus (shift g y x)
    let q := bank 4 i w h.length ss
    let j := visit q h
    have hq : j.length=h.length+ss.length*width 4 := by
      rw [show j=visit q h from rfl,grow,show q=bank 4 i w h.length ss from rfl,bankSize]
    have t := ih (i+4) (port 4 h.length ss) (fun x => f (shift g (v.take 4) x))
      j (v.drop 4) (keep q p.2) b
      (fun x => fetch 4 i w ss x (fullSet x) h _ a p.1 _ (ready _))
    rw [hq] at t
    rw [drive,append,List.length_cons,
      show h.length+steps ss.length k (gs.length+1)-1=
        h.length+ss.length*width 4+steps ss.length k gs.length-1 by
        unfold steps;rw [Nat.succ_mul gs.length];omega]
    exact t

def constants (m : Nat) : Program := [(m,m),(m,m)]
def literal (m : Nat) (b : Bool) := if b then m else m+1

theorem known (h : List Bool) (b : Bool) :
    HoldsAt (visit (constants h.length) h) (literal h.length b) b := by
  have a : fire h (h.length,h.length)=true := by
    simp [fire,read,List.getElem?_eq_none]
  have r : fire (h++[true]) (h.length,h.length)=false := by simp [fire,newest]
  rw [constants,visit,visit,visit,a,r]
  cases b
  · refine ⟨by simp [literal],?_⟩
    simpa [literal] using newest (h++[true]) false
  refine ⟨by simp [literal],?_⟩
  exact (extra (h++[true]) false h.length (by simp)).trans (newest h true)

end Rule30.Succinct.Complex.Nor.Mux
