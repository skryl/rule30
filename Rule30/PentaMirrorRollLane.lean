import Rule30.PentaMirrorRollHit

/-! Only the right, previous and left data bits accompany the
ordinary marker orbit. There is no moving mark or color register. -/
namespace Rule30.Penta.Mirror.Roll
set_option Elab.async false
set_option maxRecDepth 4096


structure State where
  strip : Strip
  east : Bits
  last : Bits
  west : Bits

def fresh (D N : Nat) (enable : Bool) (a : Bits) : State :=
  ⟨pack D N (seed enable),fun _ => false,fun _ => false,a⟩

def ray (s : State) (x : Bool) : Bits
  | 0 => x
  | i+1 => s.east (i+1)

def bounce (p : Nat → Color) (s : State) (x : Bool) (i : Nat) :=
  pass p s.strip i && pick (p i) (ray s x i) (s.last i)

def update (w : Nat → Nat) (p : Nat → Color) (s : State) (x : Bool) : State :=
  ⟨turn w s.strip,fun i => ray s x (i-1),ray s x,
    fun i => s.west (i+1) || bounce p s x (i+1)⟩

def line (D N : Nat) (enable : Bool) (a b : Bits) : Nat → State
  | 0 => fresh D N enable a
  | t+1 => update (size D N) (panel D N) (line D N enable a b t) (b t)

theorem outward (D N : Nat) (e : Bool) (a b : Bits) (i t : Nat) (l : i≤t) :
    ray (line D N e a b t) (b t) i=b (t-i) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [show t+1-(i+1)=t-i by omega]
      exact ih t (by omega)

theorem previous (D N : Nat) (e : Bool) (a b : Bits) (i t : Nat) (l : i<t) :
    (line D N e a b t).last i=b (t-i-1) := by
  cases t with
  | zero => omega
  | succ t =>
    change ray (line D N e a b t) (b t) i=_
    rw [outward _ _ _ _ _ _ _ (by omega)]
    congr 1;omega

variable {D N : Nat} (g : Good D N) (e : Bool) (a b : Bits)
include g

theorem ordinary (t : Nat) :
    (line D N e a b t).strip=pack D N (run (seed e) t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [line,update];dsimp only;rw [ih,physical g,run]

theorem sample (k : Nat) :
    let t := date D N k
    let i := place D N k
    let z := line D N e a b t
    pick (panel D N i) (ray z (b t) i) (z.last i)=b (send k) := by
  have h := (coords g k).2.1
  unfold early send at h
  dsimp only
  rw [location g,outward _ _ _ _ _ _ _ (by omega),previous _ _ _ _ _ _ _ (by omega),flash]
  split <;> rw [pick] <;> congr 1 <;> unfold send <;> omega

theorem reflected (t i : Nat) :
    bounce (panel D N) (line D N e a b t) (b t) i=true ↔
      e=true ∧ ∃k,t=date D N k ∧ i=place D N k ∧ b (send k)=true := by
  rw [bounce,Bool.and_eq_true,ordinary g,hits g]
  constructor
  · rintro ⟨⟨y,k,rfl,rfl⟩,p⟩
    exact ⟨y,k,rfl,rfl,(sample g e a b k).symm.trans p⟩
  rintro ⟨y,k,rfl,rfl,p⟩
  exact ⟨⟨y,k,rfl,rfl⟩,(sample g e a b k).trans p⟩

end Rule30.Penta.Mirror.Roll
