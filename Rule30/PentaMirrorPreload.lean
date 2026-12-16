import Rule30.PentaMirrorEcho

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}

/-- The only change at installation is an initial assignment to the
westward arm. The same shift carries initial and reflected data. -/
def preload (D N : Nat) (a : Bits) : Lane :=
  {initial D N with west:=a}

def loaded (D N : Nat) (a b : Bits) : Nat → Lane
  | 0 => preload D N a
  | t+1 => tick (loaded D N a b t) (b t)

def add (z : Lane) (a : Bits) (t : Nat) :=
  {z with west:=fun i => z.west i || a (i+t)}

theorem addStep (z : Lane) (a : Bits) (b : Bool) (t : Nat) :
    tick (add z a t) b=add (tick z b) a (t+1) := by
  have f : (fun i : Nat => (z.west (i+1) || a (i+1+t)) || reflect z b (i+1))=
      fun i => (z.west (i+1) || reflect z b (i+1)) || a (i+(t+1)) := by
    funext i
    rw [show i+1+t=i+(t+1) by omega,Bool.or_assoc,Bool.or_comm (a _),Bool.or_assoc]
  unfold tick add
  congr 1


theorem split (D N : Nat) (a b : Bits) (t : Nat) :
    loaded D N a b t=add (lane D N b t) a t := by
  induction t with
  | zero => simp [loaded,preload,initial,add,lane]
  | succ t ih => rw [loaded,ih,addStep,lane]

theorem output (D N : Nat) (a b : Bits) (t : Nat) :
    (loaded D N a b t).west 0=((lane D N b t).west 0 || a t) := by
  simp only [split,add,Nat.zero_add]


end Rule30.Penta.Mirror
