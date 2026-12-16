import Rule30.Simulation

/-! The list of popped symbols of a halting cyclic tag computation
has a static, one-pass certificate. The producer reads the proposed
list once, rotating through a fixed table. It never reads a queue. -/
namespace Rule30.TrackPairRead
open CTS (Program Config halted next initial)
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {p : Program}

def rotate (i : Fin p.size) : Fin p.size := ⟨(i.val+1)%p.size,Nat.mod_lt _ p.positive⟩

def output (p : Program) (i : Fin p.size) (b : Bool) : List Bool :=
  if b then p.rules i else []

def emits (p : Program) : Fin p.size → List Bool → List Bool
  | _,[] => []
  | i,b::u => output p i b ++ emits p (rotate (p:=p) i) u

def fits (c : Config p) (h : List Bool) := h=c.tape++emits p c.phase h

theorem shift (i : Fin p.size) (b : Bool) (w : List Bool) :
    next (p:=p) ⟨i,b::w⟩=⟨rotate (p:=p) i,w++output p i b⟩ := by
  cases b <;> simp [next,rotate,output]

theorem strip (i : Fin p.size) (b : Bool) (w r : List Bool) :
    fits (p:=p) ⟨i,b::w⟩ (b::r) ↔ fits (next (p:=p) ⟨i,b::w⟩) r := by
  rw [shift]
  simp [fits,emits,List.append_assoc]

theorem solution (c : Config p) (n : Nat)
    (u : halted (iterateSource next c n)) :
    ∃h,h.length≤n ∧ fits c h := by
  induction n generalizing c with
  | zero =>
    change c.tape=[] at u
    exact ⟨[],Nat.le_refl _,by simp [fits,emits,u]⟩
  | succ n ih =>
    rcases c with ⟨i,_|⟨b,w⟩⟩
    · exact ⟨[],Nat.zero_le _,rfl⟩
    obtain ⟨r,l,f⟩ := ih _ (show halted (iterateSource next (next (p:=p) ⟨i,b::w⟩) n) from u)
    exact ⟨b::r,Nat.succ_le_succ l,(strip ..).mpr f⟩

theorem sound (c : Config p) (h : List Bool) (f : fits c h) :
    ∃n,n≤h.length ∧ halted (iterateSource next c n) := by
  induction h generalizing c with
  | nil =>
    have e : c.tape=[] := by simpa [fits,emits,eq_comm] using f
    exact ⟨0,Nat.le_refl _,e⟩
  | cons b h ih =>
    rcases c with ⟨i,_|⟨d,w⟩⟩
    · exact ⟨0,Nat.zero_le _,rfl⟩
    have e : b=d := (List.cons.inj f).1
    subst d
    obtain ⟨m,l,g⟩ := ih _ ((strip i b w h).mp f)
    exact ⟨m+1,Nat.succ_le_succ l,g⟩

theorem stopWord (c : Config p) :
    (∃h,fits c h) ↔ Halts next halted c := by
  constructor
  · rintro ⟨h,f⟩
    obtain ⟨n,_,g⟩ := sound c h f
    exact ⟨n,g⟩
  rintro ⟨n,u⟩
  obtain ⟨h,_,f⟩ := solution c n u
  exact ⟨h,f⟩

end Rule30.TrackPairRead
