import Rule30.CopperGuardScout

/-!
Compare the two forward scouts. Whichever sees the longer gap is
the exact survivor. A tie means the queue is empty.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open Pulse (Word)
open CTS (Program)
open Queue (launch body)
open Queue.Echo (Trace Launch compareAt)

def choice (u v : Bool) : Option Bool :=
  if u then some false else if v then some true else none

def seat (s a t : Nat) (u v : Bool) :=
  if u then t else if v then a else s

def Read (L : Trace) (s r : Nat) (b : Option Bool) (y t : Nat) :=
  ∃ a u v, Wins L s r 302 a ∧ Wins L s a 512 t ∧
    compareAt L a t u ∧ compareAt L t a v ∧
    b=choice u v ∧ y=seat s a t u v

variable {L : Trace} {s r a t y z j : Nat} {p : Program} {b c : Option Bool}

theorem Read.unique (h : Read L s r b y t) (g : Read L s r c z a) :
    b=c ∧ y=z ∧ t=a := by
  obtain ⟨i,u,v,d,e,f,k,rfl,rfl⟩ := h
  obtain ⟨i',u',v',d',e',f',k',rfl,rfl⟩ := g
  obtain rfl := d.unique d'
  obtain rfl := e.unique e'
  obtain rfl := Queue.Echo.Scan.unique f f'
  obtain rfl := Queue.Echo.Scan.unique k k'
  exact ⟨rfl,rfl,rfl⟩

theorem Read.forward (h : Read L s r b y t) (g : s≤r) :
    s≤y ∧ y≤t ∧ r≤t := by
  obtain ⟨i,u,v,d,e,_,_,_,rfl⟩ := h
  have := d.advances
  have := e.advances
  cases u <;> cases v <;> simp [seat] <;> omega

def position (s j : Nat) (b : Bool) := if b then early s j else late s j

theorem empty (h : Launch p L s j (encode [])) (g : Near s r j) :
    Read L s r none s (late s j) := by
  have a := h.level (m:=603) (d:=2) (k:=75) (by decide)
  have z := h.level (m:=1627) (d:=2) (k:=203) (by decide)
  have d := candidates h g
  exact ⟨_,false,false,d.1,d.2,by
    simpa [compareAt] using Queue.Echo.order a z,by
    simpa [compareAt] using Queue.Echo.order z a,rfl,rfl⟩

theorem packetRead {b : Bool} {w : Word} (h : Launch p L s j (encode (b::w)))
    (g : Near s r j) : Read L s r (some b) (position s j b) (late s j) := by
  have d := candidates h g
  cases b
  · have a := h.level (m:=603) (d:=10) (k:=1+2*body (encode w)) (by
      simp [first,body,Bool.toNat];omega)
    have z := h.level (m:=1627) (d:=12) (k:=body (encode w)/2) (by
      have := Queue.twice (encode w)
      simp [first,body,Bool.toNat];omega)
    exact ⟨_,true,false,d.1,d.2,by
      simpa [compareAt] using Queue.Echo.order a z,by
      simpa [compareAt] using Queue.Echo.order z a,rfl,rfl⟩
  · have a := h.level (m:=603) (d:=12) (k:=body (encode w)/2) (by
      have := Queue.twice (encode w)
      simp [first,body,Bool.toNat];omega)
    have z := h.level (m:=1627) (d:=10) (k:=2+2*body (encode w)) (by
      simp [first,body,Bool.toNat];omega)
    exact ⟨_,false,true,d.1,d.2,by
      simpa [compareAt] using Queue.Echo.order a z,by
      simpa [compareAt] using Queue.Echo.order z a,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
