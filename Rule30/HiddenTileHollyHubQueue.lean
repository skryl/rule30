import Rule30.HiddenTileHollyHubRun

/-! On the ordinary orbit the three preceding admissions are
simultaneously present at fixed sites. An intervention on a single
admission leaves the two older items in their original order. -/
namespace Rule30.HiddenTile.Holly.Home.Hub

def head (x : Row) (k : Nat) := !orbit x k 4
def waiting (x : Row) (k : Nat) := orbit x k 6
def pending (x : Row) (k : Nat) := orbit x k 7
def pin (x : Row) (k : Nat) := run x (period*k+62231) 3372

variable {x : Row} {i : Value} {p : Program} {n : Nat}

theorem Ready.digits (g : Ready x p n i) (k : Nat) :
    head x k=first (state (maps p) n i k) ∧
    waiting x k=second (state (maps p) n i k) ∧
    pending x k=third (state (maps p) n i k) := by
  have h := Packet.cells (g.after k)
  exact ⟨congrArg Bool.not h.1,h.2⟩

theorem Ready.arrival (g : Ready x p n i) (k : Nat) :
    pin x k=item (p (n+k)) (state (maps p) n i k) := by
  rw [pin,run_add]
  exact (g.after k).round.pin

theorem Ready.action (g : Ready x p n i) (k : Nat) :
    head x (k+1)=waiting x k ∧ waiting x (k+1)=pending x k ∧
    pending x (k+1)=pin x k := by
  rw [(g.digits _).1,(g.digits _).2.1,(g.digits _).2.1,(g.digits _).2.2,
    (g.digits _).2.2,g.arrival,state,maps,next]
  exact firstNext _ _

theorem Ready.signal (g : Ready x p n i) (k : Nat) :
    pin x k=((p (n+k)).mask ^^
      ((p (n+k)).carry && (head x k && !waiting x k && !pending x k))) := by
  rw [g.arrival,item,live_iff,(g.digits _).1,(g.digits _).2.1,(g.digits _).2.2]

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
    let z := run (change x k v) 7306
    head z 0=waiting x k ∧ head z 1=pending x k ∧ head z 2=v := by
  have h := g.write k v
  dsimp only
  rw [(h.old 0).1,(h.old 0).2,(h.digits 0).1,(h.digits 0).2.1,(h.digits 0).2.2,
    state,(g.digits k).2.1,(g.digits k).2.2]
  exact firstNext _ _

def stream (d : Nat → Bool) : Program := fun k => ⟨false,d k⟩

theorem independent {d : Nat → Bool} (g : Ready x (stream d) 0 i) (k : Nat) :
    head x (k+3)=d k ∧ waiting x (k+3)=d (k+1) ∧ pending x (k+3)=d (k+2) := by
  have h (j : Nat) : pin x j=d j := by rw [g.signal];simp [stream]
  rw [←h k,←h (k+1),←h (k+2)]
  exact g.three k

theorem recovered (g : Ready x p n i) (k : Nat) :
    (head x (k+3) ^^ ((p (n+k)).carry &&
      (head x k && !head x (k+1) && !head x (k+2))))=(p (n+k)).mask := by
  rw [(g.three k).1,(g.old k).1,(g.old k).2,g.signal]
  exact (by decide : ∀a b : Bool,((a ^^ b) ^^ b)=a) _ _

end Rule30.HiddenTile.Holly.Home.Hub
