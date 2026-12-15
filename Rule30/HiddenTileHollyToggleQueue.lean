import Rule30.HiddenTileHollyToggleRun

/-! On the ordinary orbit the three preceding admissions are
simultaneously present at fixed sites. An intervention on a single
admission leaves the two older items in their original order. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle

def head (x : Row) (k : Nat) := !orbit x k 4
def waiting (x : Row) (k : Nat) := orbit x k 6
def pending (x : Row) (k : Nat) := orbit x k 7
def pin (x : Row) (k : Nat) := run x (period*k+66987) 1184

variable {x : Row} {i : Value} {p : Program} {n : Nat}

theorem Ready.digits (g : Ready x p n i) (k : Nat) :
    head x k=Hub.first (state (maps p) n i k) ∧
    waiting x k=Hub.second (state (maps p) n i k) ∧
    pending x k=Hub.third (state (maps p) n i k) := by
  have h := Packet.cells (g.after k)
  exact ⟨congrArg Bool.not h.1,h.2⟩

theorem Ready.arrival (g : Ready x p n i) (k : Nat) :
    pin x k=(p (n+k)) (state (maps p) n i k) := by
  rw [pin,run_add]
  exact (g.after k).round.pin

theorem Ready.action (g : Ready x p n i) (k : Nat) :
    head x (k+1)=waiting x k ∧ waiting x (k+1)=pending x k ∧
    pending x (k+1)=pin x k := by
  rw [(g.digits _).1,(g.digits _).2.1,(g.digits _).2.1,(g.digits _).2.2,
    (g.digits _).2.2,g.arrival,state,maps,next]
  exact Hub.firstNext _ _

theorem Ready.three (g : Ready x p n i) (k : Nat) :
    head x (k+3)=pin x k ∧ waiting x (k+3)=pin x (k+1) ∧ pending x (k+3)=pin x (k+2) := by
  rw [(g.action (k+2)).1,(g.action (k+1)).2.1,(g.action k).2.2,
    (g.action (k+2)).2.1,(g.action (k+1)).2.2,(g.action (k+2)).2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem Ready.old (g : Ready x p n i) (k : Nat) :
    head x (k+1)=waiting x k ∧ head x (k+2)=pending x k := by
  rw [(g.action (k+1)).1,(g.action k).2.1,(g.action k).1]
  exact ⟨rfl,rfl⟩

theorem Ready.retained (g : Ready x p n i) (k : Nat) (v : Bool) :
    let z := run (change x k v) 2550
    head z 0=waiting x k ∧ head z 1=pending x k ∧ head z 2=v := by
  have h := g.write k v
  dsimp only
  rw [(h.old 0).1,(h.old 0).2,(h.digits 0).1,(h.digits 0).2.1,(h.digits 0).2.2,
    state,(g.digits k).2.1,(g.digits k).2.2]
  exact Hub.firstNext _ _

def stream (d : Nat → Bool) : Program := fun k _ => d k

theorem independent {d : Nat → Bool} (g : Ready x (stream d) 0 i) (k : Nat) :
    head x (k+3)=d k ∧ waiting x (k+3)=d (k+1) ∧ pending x (k+3)=d (k+2) := by
  have h (j : Nat) : pin x j=d j := by rw [g.arrival];simp [stream]
  rw [←h k,←h (k+1),←h (k+2)]
  exact g.three k

def rotate : Program := fun _ => Hub.first

theorem persists (g : Ready x rotate n i) (k : Nat) :
    head x (k+3)=head x k ∧ waiting x (k+3)=waiting x k ∧ pending x (k+3)=pending x k := by
  have h (j : Nat) : pin x j=head x j := (g.arrival j).trans (g.digits j).1.symm
  rw [←(g.old k).1,←(g.old k).2,←h k,←h (k+1),←h (k+2)]
  exact g.three k

theorem edited (g : Ready x rotate n i) (k : Nat) (v : Bool) (a : Nat) :
    let z := run (change x k v) 2550
    head z (3*a)=waiting x k ∧ head z (3*a+1)=pending x k ∧ head z (3*a+2)=v := by
  induction a with
  | zero => exact g.retained k v
  | succ a ih =>
    dsimp only at ih ⊢
    have h := g.write k v
    rw [Nat.mul_succ,show 3*a+3+1=3*a+1+3 by omega,show 3*a+3+2=3*a+2+3 by omega,
      (persists h _).1,(persists h _).1,(persists h _).1]
    exact ih

end Rule30.HiddenTile.Holly.Home.Toggle
