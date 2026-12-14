import Rule30.WatchVaultCode

/-!
Coordinates for the register pair and the external store.
After t ticks and displacement w the observation at offset i reads
physical site i−w, in the frame starting at zero.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail

def frame (z : Row) (t w : Nat) := shift w (run z t)
def source (m : Program) (p : Rail) (x : Nat) := build (compile m p) x

def Stored (z : Row) (b : Bool) := z 4=false ∧ z 36=true ∧ z 47=b
def Pair (z : Row) (i : Duet.State) := z 4=Duet.first i ∧ z 36=Duet.second i

theorem reset (z : Row) : frame z 0 0=z := shift_zero _

theorem frames (z : Row) (t w u v : Nat) :
    frame (frame z t w) u v=frame z (t+u) (w+v) := by
  rw [frame,frame,frame,moved,run_add,shifts]

theorem depart {m : Program} {x : Nat} (h : legal m x=true) (p : Rail) :
    frame (source m p x) (time m) (width m)=build p (result m x) := by
  have a := journey h p
  rw [start,moved] at a
  exact a

theorem sources (m n : Program) (p : Rail) (x : Nat) :
    source (m++n) p x=source m (compile n p) x := by
  rw [source,source,(join m n p x).2.2.1]

theorem through {m : Program} {x : Nat} (h : legal m x=true) (n : Program) (p : Rail) :
    frame (source (m++n) p x) (time m) (width m)=source n p (result m x) := by
  rw [sources,depart h]
  rfl

theorem visible {x : Nat} {s : Slot} (h : s.pattern.has x) (n : Program) (p : Rail) :
    Stored (source n p x) s.bit := s.stored h _

theorem count {x : Nat} (h : Duet.Holds x 2) (c : Cmd) (p : Rail) (i : Nat)
    (e : i≤c.increments) :
    Pair (frame (source c.code p x) (30*i) (12*i)) (rotate i 2) := by
  obtain ⟨a,b⟩ := rolling h i
  have d : c.increments=i+(c.increments-i) := by omega
  rw [c.layout.1,c.entry,d,turns_add,List.append_assoc,List.append_assoc,
    ←(turns_size i).1,←(turns_size i).2,through a]
  exact Duet.entry b _

theorem mask_pair (c : Cmd) :
    Duet.first (rotate c.increments 2)=false ∧ Duet.second (rotate c.increments 2)=c.arg := by
  have h : rotate c.increments 2=answer c.arg := by
    apply Fin.ext
    rw [roll,Cmd.increments]
    have v : (2:Duet.State).val=2 := rfl
    rw [v]
    cases c.arg
    · change (2+(8*c.delay+2))%4=0
      omega
    change (2+(8*c.delay+0))%4=2
    omega
  rw [h]
  cases c.arg <;> decide

end Rule30.Watched.Control.Motion.Vault
