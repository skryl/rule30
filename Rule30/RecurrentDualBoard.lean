import Rule30.RecurrentDualTape

/-!
A tape of independently preloaded pairs at fixed right-moving rays.
All first writes occur in one row. All second writes occur in the
very next row. Each second visit has a fresh independent control.
Changing either first output changes precisely the corresponding
second output while preserving every other addressed write.
-/
namespace Rule30.Recurrent.Dual
open Line

def intervals (n : Nat) := (wait (epoch n)-96)/8

theorem length (n : Nat) : elapsed intervals n = wait (epoch n) := by
  have u : span (epoch n) < 2^(span (epoch n)) := Nat.lt_two_pow_self
  have v : 1800 ≤ span (epoch n) := by unfold span;omega
  unfold elapsed intervals wait
  omega

theorem counts (n : Nat) : count intervals n = epoch n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,ih,length,epoch]

def panel (ps : List Command) (a b : Bool) (n : Nat) := snapshot (origin intervals ps a b) n

def ray (i : Nat) (v : Bool) : Int := (if v then -5 else -9)-19*(epoch i:Int)
def front (x : Row) (i : Nat) := (x (ray i false), x (ray i true))
def arms (x : Row) (i : Nat) (v : Bool) :=
  (x (ray i v+1),x (ray i v+2))

theorem wide {i j : Nat} (lt : i < j) (v w : Bool) :
    ray j w + 1990 < ray i v := by
  have p := apart_address lt
  unfold address at p
  unfold ray
  split <;> split <;> omega

theorem physical (ps : List Command) (a b : Bool) (n : Nat) (i : Int) :
    panel ps a b n i = run (input intervals ps a b) (416+13*epoch n)
      (i-192+13*(epoch n:Int)) := by
  unfold panel snapshot origin Ruler.frame frame
  rw [translate,← run_add]
  congr 1
  omega

theorem there (ps : List Command) (a b : Bool) (n i : Nat) (le : i ≤ n)
    (t : Nat) (z : Int) (lo : -832 ≤ z-t) :
    Ruler.frame (panel ps a b n) t (z-t-19*(epoch i:Int)) =
      run (visit intervals ps a b i) t z := by
  rw [visit,counts,Ruler.frame,show z-t-19*(epoch i:Int)+t=z-19*(epoch i:Int) by omega,
      ← translate]
  exact light_cone (fun k low _ => recovered (blank _ _ _ _) _ _ le k (by omega))

theorem current (ps : List Command) (a b : Bool) (n i : Nat) (le : i ≤ n) :
    Ruler.frame (panel ps a b n) 4 (address i) = control a b ps i := by
  rw [← output intervals]
  exact there _ _ _ _ _ le 4 72 (by decide)

theorem at_zero (ps : List Command) (a b : Bool) (n i : Nat) (le : i ≤ n)
    (z : Int) (lo : -832 ≤ z) :
    panel ps a b n (z-19*(epoch i:Int)) = visit intervals ps a b i z := by
  have p := there ps a b n i le 0 z (by omega)
  simpa only [Ruler.origin,Int.natCast_zero,Int.sub_zero,run] using p

variable {p : Command} (ps : List Command) (a b : Bool) (n i : Nat)

theorem preload (le : i ≤ n) (eq : ps[i]? = some p) :
    front (panel ps a b n) i = data p ∧
    panel ps a b n (-3-19*(epoch i:Int)) = select p := by
  have h := ((active intervals ps a b i).setup eq).fields
  change (panel ps a b n (-9-19*(epoch i:Int)),panel ps a b n (-5-19*(epoch i:Int))) = _ ∧ _
  rw [at_zero _ _ _ _ _ le _ (by decide),at_zero _ _ _ _ _ le _ (by decide),
    at_zero _ _ _ _ _ le _ (by decide),h.1,h.2.1,h.2.2]
  exact ⟨rfl,rfl⟩

theorem first_visit (le : i ≤ n) (eq : ps[i]? = some p) :
    let y := Ruler.frame (panel ps a b n) 58
    front y i = write1 p (control a b ps i) ∧
    arms y i false = (!(select p),false) ∧
    arms y i true = (select p,false) := by
  have h := ((active intervals ps a b i).setup eq).firstWrite false
  rw [unmarked,Bool.xor_false] at h
  have f (z : Int) (lo : -774 ≤ z) :
      Ruler.frame (panel ps a b n) 58 (z-19*(epoch i:Int)) =
      run (visit intervals ps a b i) 58 (z+58) := by
    rw [← there _ _ _ _ _ le _ _ (by omega)]
    congr 1
    omega
  have u := f (-9) (by decide)
  have v := f (-5) (by decide)
  have s (w : Bool) :
      arms (Ruler.frame (panel ps a b n) 58) i w =
        (run (visit intervals ps a b i) 58 ((if w then 53 else 49)+1),
         run (visit intervals ps a b i) 58 ((if w then 53 else 49)+2)) := by
    unfold arms ray
    rw [← there _ _ _ _ _ le _ _ (by split <;> omega),
      ← there _ _ _ _ _ le _ _ (by split <;> omega)]
    rw [show (if w then (-5:Int) else -9)-19*(epoch i:Int)+1 =
      (if w then 53 else 49)+1-↑(58:Nat)-19*(epoch i:Int) by split <;> omega,
      show (if w then (-5:Int) else -9)-19*(epoch i:Int)+2 =
      (if w then 53 else 49)+2-↑(58:Nat)-19*(epoch i:Int) by split <;> omega]
  dsimp only
  rw [s,s]
  simp only [read,Prod.mk.injEq] at h
  rw [show (-9:Int)+58=49 by decide] at u
  rw [show (-5:Int)+58=53 by decide] at v
  simp only [front,ray,if_false,if_true,Bool.false_eq_true,u,v,h.1.1,h.1.2.1,h.1.2.2,
    h.2.1,h.2.2.1,h.2.2.2,and_self]

theorem next_site (x : Row) (j : Int) :
    Ruler.frame x 1 j = (x j ^^ (x (j+1) || x (j+2))) := by
  simp only [Ruler.frame,run,step,localRule]
  rw [show j+↑(1:Nat)-1=j by omega,show j+↑(1:Nat)+1=j+2 by omega]
  rfl

theorem rewrite (x : Row) (c : Bool)
    (l : arms x i false = (!c,false)) (r : arms x i true = (c,false)) :
    front (Ruler.frame x 1) i = invert (front x i) c := by
  simp only [arms,Prod.mk.injEq] at l r
  simp [front,invert,next_site,l.1,l.2,r.1,r.2]

theorem second_visit (le : i ≤ n) (eq : ps[i]? = some p) :
    let y := Ruler.frame (panel ps a b n) 58
    let z := Ruler.frame (panel ps a b n) 59
    front z i = invert (front y i) (select p) ∧
    front z i = write2 p (control a b ps i) := by
  have h := first_visit ps a b n i le eq
  dsimp only at h ⊢
  rw [show (59:Nat)=58+1 by rfl,Ruler.add,rewrite _ _ _ h.2.1 h.2.2,h.1]
  exact ⟨rfl,rfl⟩

theorem link (lt : i < n) (eq : ps[i]? = some p) :
    Ruler.frame (panel ps a b n) 59 (ray i false) =
      Ruler.frame (panel ps a b n) 4 (address (i+1)) := by
  rw [current _ _ _ _ _ lt,control,eq]
  have h := congrArg Prod.fst (second_visit ps a b n i (by omega) eq).2
  simp only [front] at h
  rw [h,act]

end Rule30.Recurrent.Dual
