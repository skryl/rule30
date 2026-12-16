import Rule30.PentaPulseRead

/-! A single chronological column determines every eastbound ray.
The last input bit enters with coefficient one. Its polarity depends
on strictly earlier samples, even when the requested moving event lies
before the crossing. -/
namespace Rule30.Penta.Post
set_option Elab.async false
abbrev Signal := Nat → Bool

def Clear (x : Row) := ∀ i, 0<i → x i=false
def trace (x : Row) : Signal := fun d => run x d 0
def ray (x : Row) (d : Int) : Signal := fun t => run x t (↑t-d)

def sum (f : Signal) : Signal
  | 0 => false
  | n+1 => sum f n ^^ f n

def adjust (a b : Signal) (d t : Nat) :=
  let f : Signal := fun j => a j || b j
  sum f d ^^ sum f t

def pair (q : Signal) : Nat → Signal × Signal
  | 0 => (fun _ => q 0,fun _ => false)
  | d+1 =>
    let z := pair q d
    (fun t => q (d+1) ^^ adjust z.1 z.2 (d+1) t,z.1)

def polarity (q : Signal) : Nat → Signal
  | 0 => fun _ => false
  | d+1 => adjust (pair q d).1 (pair q d).2 (d+1)

def read (q : Signal) (d t : Nat) := q d ^^ polarity q d t

theorem pair_read (q : Signal) (d : Nat) : (pair q d).1 = read q d := by
  cases d with
  | zero => funext t;simp [pair,read,polarity]
  | succ => rfl

variable {q q' : Signal} {x : Row} {d : Nat}

theorem past (a : ∀ i≤d, q i=q' i) : pair q d=pair q' d := by
  induction d with
  | zero => simp [pair,a 0 (Nat.le_refl _)]
  | succ d ih =>
    rw [pair,pair,ih (fun i l => a i (by omega)),a _ (Nat.le_refl _)]

theorem causal (a : ∀ i<d, q i=q' i) : polarity q d = polarity q' d := by
  cases d with
  | zero => rfl
  | succ d => rw [polarity,polarity,past (d:=d) (fun i l => a i (by omega))]

theorem advance (x : Row) (d : Int) (t : Nat) :
    ray x d (t+1) = (ray x d t ^^ (ray x (d-1) t || ray x (d-2) t)) := by
  simp only [ray,run,step,localRule]
  rw [show ↑(t+1)-d-1=↑t-d by omega,show ↑(t+1)-d+1=↑t-(d-2) by omega,
    show ↑(t+1)-d=↑t-(d-1) by omega]

theorem spread (x : Row) (d : Int) (a b : Nat) :
    ray x d b = (ray x d a ^^ adjust (ray x (d-1)) (ray x (d-2)) a b) := by
  let f : Signal := fun t => ray x (d-1) t || ray x (d-2) t
  have g (t : Nat) : ray x d t=(ray x d 0 ^^ sum f t) := by
    induction t with
    | zero => simp [sum]
    | succ t ih => rw [advance,ih,sum, Bool.xor_assoc]
  rw [g b,g a,adjust]
  exact (by decide : ∀ u v w : Bool, (u ^^ w) = ((u ^^ v) ^^ (v ^^ w))) _ _ _

theorem vacant (e : Clear x) (i : Int) (h : i<0) : ray x i = fun _ => false := by
  funext t
  exact TrackOrigin.endsAt e t _ (by omega)

theorem tip (e : Clear x) : ray x 0 = fun _ => trace x 0 := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [advance,ih,vacant e _ (by decide),vacant e _ (by decide)]
    simp

theorem crosses (x : Row) (d : Nat) : ray x (d:Int) d = trace x d := by
  rw [ray,Int.sub_self,trace]

theorem carry (e : Clear x) (d : Nat) :
    (pair (trace x) d).1 = ray x ↑d ∧ (pair (trace x) d).2 = ray x (↑d-1) := by
  induction d with
  | zero => exact ⟨(tip e).symm,(vacant e _ (by decide)).symm⟩
  | succ d ih =>
    rw [pair]
    constructor
    · funext t
      change (trace x (d+1) ^^ adjust _ _ _ _) = _
      rw [ih.1,ih.2,spread x (↑(d+1)) (d+1) t,crosses,
        show (↑(d+1):Int)-1=↑d by omega,show (↑(d+1):Int)-2=↑d-1 by omega]
    change (pair (trace x) d).1 = _
    rw [ih.1,show (↑(d+1):Int)-1=↑d by omega]

theorem exact (e : Clear x) (d t : Nat) :
    read (trace x) d t = run x t (↑t-↑d) := by
  rw [←pair_read,(carry e d).1]
  rfl

theorem last (e : Clear x) (d t : Nat) :
    run x t (↑t-↑d)=true ↔ trace x d ≠ polarity (trace x) d t := by
  rw [←exact e,read]
  exact (by decide : ∀a b : Bool, (a ^^ b)=true ↔ a≠b) _ _

end Rule30.Penta.Post
