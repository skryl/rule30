import Rule30.Ruler
import Rule30.Cascade

/-!
A transversal to the unit-speed rays of Rule 30. One literal cell
on each ray fixes that ray for all times if its two upper neighbors
are known. Two consecutive layers are enough for the recursion.
All finite evaluations use ordinary Boolean folds.
-/
namespace Rule30.ForwardSlice
open Ruler (frame)

abbrev Lane := Nat → Bool
abbrev Data := Nat → Nat × Bool

def ray (x : Row) (i : Int) : Lane := fun t => frame x t i

def blank (x : Row) (a : Int) := ∀ i>a, x i=false

def covers (s : Data) (x : Row) (a : Int) :=
  ∀ k, (s k).2=ray x (a-k) (s k).1

def sum (f : Lane) : Nat → Bool
  | 0 => false
  | i+1 => sum f i ^^ f i

def drive (u v : Lane) : Lane := fun t => u t || v t

/-- Choose the integration constant by measuring one bit at time b.1. -/
def sweep (u v : Lane) (b : Nat × Bool) : Lane :=
  fun t => b.2 ^^ sum (drive u v) b.1 ^^ sum (drive u v) t

def pair (s : Data) : Nat → Lane × Lane
  | 0 => (fun _ => false,fun _ => false)
  | k+1 =>
    let (u,v) := pair s k
    (sweep u v (s k),u)

def read (s : Data) (k : Nat) : Lane := (pair s (k+1)).1

def project (a : Int) (s : Data) (t : Nat) : Row :=
  fun i => if a<i then false else read s (a-i).toNat t

theorem update (x : Row) (i : Int) (t : Nat) :
    ray x i (t+1)=
      (ray x i t ^^ drive (ray x (i+1)) (ray x (i+2)) t) := by
  unfold drive ray frame
  rw [run,step,localRule,show i+↑(t+1:Nat)-1=i+↑t by omega,
    show i+↑(t+1:Nat)+1=i+2+↑t by omega,
    show i+↑(t+1:Nat)=i+1+↑t by omega]

theorem integrated (x : Row) (i : Int) (t : Nat) :
    sum (drive (ray x (i+1)) (ray x (i+2))) t = (ray x i 0 ^^ ray x i t) := by
  induction t with
  | zero => simp [sum]
  | succ t ih => rw [sum,ih,update,Bool.xor_assoc]

theorem swept (x : Row) (i : Int) (b : Nat × Bool) (h : b.2=ray x i b.1) :
    sweep (ray x (i+1)) (ray x (i+2)) b = ray x i := by
  funext t
  rw [sweep,integrated,integrated,h]
  exact (show ∀ a b c : Bool, (b ^^ (a ^^ b) ^^ (a ^^ c))=c by decide) _ _ _

variable {x : Row} {a : Int} {s z : Data}

theorem blank.dark (h : blank x a) {i : Int} (g : a<i) :
    ray x i=fun _ => false := by
  funext t
  have f := Cascade.ahead x a h t (a-i) (by omega)
  unfold Cascade.frame at f
  rw [show a+↑t-(a-i)=i+↑t by omega] at f
  exact f

theorem layers (h : blank x a) (g : covers s x a) (k : Nat) :
    pair s k=(ray x (a-k+1),ray x (a-k+2)) := by
  induction k with
  | zero =>
    rw [pair,h.dark (by omega : a<a-↑(0:Nat)+1),h.dark (by omega : a<a-↑(0:Nat)+2)]
  | succ k ih =>
    rw [pair,ih]
    dsimp only
    rw [swept _ _ _ (g k),show a-↑(k+1:Nat)+1=a-↑k by omega,
      show a-↑(k+1:Nat)+2=a-↑k+1 by omega]

theorem exact (h : blank x a) (g : covers s x a) (k : Nat) :
    read s k = ray x (a-k) := by
  rw [read,layers h g,show a-↑(k+1:Nat)+1=a-↑k by omega]

theorem diagram (h : blank x a) (g : covers s x a) (t : Nat) :
    project a s t=frame x t := by
  funext i
  rw [project]
  split
  · rename_i e
    exact congrFun (h.dark e).symm t
  rw [exact h g,show a-↑(a-i).toNat=i by omega]
  rfl

theorem paired (k : Nat) (h : ∀ i<k, s i=z i) : pair s k=pair z k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pair,pair,ih (fun i e => h i (by omega)),h k (by omega)]

theorem causal (k : Nat) (h : ∀ i≤k, s i=z i) : read s k=read z k := by
  rw [read,read,paired _ (fun i e => h i (by omega))]

/-- At finite time the intermediate sums have a shared finite bound. -/
theorem limited (m : Nat) {u v f g : Lane} (a : ∀ i<m, u i=f i)
    (b : ∀ i<m, v i=g i) (z : Nat × Bool) (h : z.1≤m) (t : Nat) (e : t≤m) :
    sweep u v z t=sweep f g z t := by
  have p (n : Nat) (w : n≤m) : sum (drive u v) n=sum (drive f g) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum,sum,ih (by omega)]
      unfold drive
      rw [a n w,b n w]
  rw [sweep,sweep,p _ h,p _ e]

end Rule30.ForwardSlice
