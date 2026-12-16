import Rule30.PentaMirrorMeet

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}

abbrev Bits := Nat → Bool

def pick : Color → Bool → Bool → Bool
  | .copy,x,_ => x
  | .prior,_,y => y
  | _,_,_ => false

theorem picks (g : Good D N) (v : Nat) (x y : Bool) :
    pick (tape D N v) x y=true ↔
      ∃k,v=due D N k ∧ pick (flash k) x y=true := by
  constructor
  · intro h
    by_cases a : v<due D N 0
    · rw [tape,if_pos a] at h
      split at h <;> contradiction
    obtain ⟨k,r,rfl,b⟩ := decomposition g v (Nat.le_of_not_lt a)
    rw [read g _ b,block] at h
    split at h
    · rename_i q
      exact ⟨k,by rw [q,Nat.add_zero],h⟩
    split at h <;> contradiction
  rintro ⟨k,rfl,b⟩
  have h := read g k (show 0<span D by have := large g;omega)
  rw [Nat.add_zero,block,if_pos rfl] at h
  rwa [h]

/-- A half-line starting at the sender. The first cell supplies the
current raw bit. Every other cell gets the bit from its western neighbor. -/
structure Lane where
  color : Nat → Color
  mark : Bits
  east : Bits
  last : Bits
  west : Bits

def initial (D N : Nat) : Lane :=
  ⟨tape D N,fun i => decide (i=0),fun _ => false,fun _ => false,fun _ => false⟩

def ray (s : Lane) (x : Bool) : Bits
  | 0 => x
  | n+1 => s.east (n+1)


def reflect (s : Lane) (x : Bool) (i : Nat) :=
  s.mark i && pick (s.color i) (ray s x i) (s.last i)

def stay (s : Lane) (i : Nat) := s.mark i && decide (s.color i≠.go)

def move (s : Lane) : Bits
  | 0 => false
  | i+1 => s.mark i && decide (s.color i=.go)

/-- Radius one. The update contains no date, length or dilation parameter. -/
def tick (s : Lane) (x : Bool) : Lane :=
  ⟨fun i => s.color (i+1),
   fun i => stay s i || move s i,
   fun i => ray s x (i-1),
   ray s x,
   fun i => s.west (i+1) || reflect s x (i+1)⟩

def lane (D N : Nat) (b : Bits) : Nat → Lane
  | 0 => initial D N
  | t+1 => tick (lane D N b t) (b t)

theorem shift (D N : Nat) (b : Bits) (t i : Nat) :
    (lane D N b t).color i=tape D N (t+i) := by
  induction t generalizing i with
  | zero => simp [lane,initial]
  | succ t ih => rw [lane,tick,ih,show t+(i+1)=t.succ+i by omega]


end Rule30.Penta.Mirror
