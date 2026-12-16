import Rule30.PentaTriadFirst

namespace Rule30.Penta.Triad
open Rule30.Penta.Counter
open Counter.Symbol
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} {p : Program Q} {i j k : Q} {q t b z : Bool} {r : Bool}
variable {s : Two.Config Q}
open Token
variable {a : Token Q} {u v w y : Word Q}

variable {L K U V : Counter.Tape Q}

/-- Three subsequent scans read an answer, broadcast it and discharge it.
The return scan uses the same answer to undo the register change. -/
def Relay (p : Program Q) (z a b : Bool) (L K : Counter.Tape Q) :=
  ∃u v,Pass p a (encoded L) b u ∧ Pass p z u z v ∧
    Pass p (xor z a) v (xor z b) (encoded K)

theorem Relay.nil (p : Program Q) (z a : Bool) : Relay p z a a [] [] :=
  ⟨[],[],rfl,rfl,rfl⟩

theorem Relay.chain (a : Relay p z q t L K) (d : Relay p z t b U V) :
    Relay p z q b (L++U) (K++V) := by
  obtain ⟨e,f,l,m,n⟩ := a
  obtain ⟨g,h,s,v,w⟩ := d
  refine ⟨e++g,f++h,?_,m.thenDo v,?_⟩
  · simpa only [encoded,List.map_append] using l.thenDo s
  simpa only [encoded,List.map_append] using n.thenDo w

theorem push (p : Program Q) (i : Q) (z q r : Bool) (c : Cell) :
    Relay p z q q [pending i r c] [current (dest i z (p i)) r c] := by
  refine ⟨[relay (pending i r c)],[clear (current (dest i z (p i)) r c)],?_⟩
  cases q <;> cases z <;> exact ⟨rfl,rfl,rfl⟩

theorem report (p : Program Q) (i : Q) (z : Bool) :
    Relay p z false z [answer i z] (middle (current (dest i z (p i)) (target (p i)))) := by
  refine ⟨[relay (answer i z)],[clear (answer i z)],?_⟩
  cases z <;> exact ⟨rfl,rfl,rfl⟩


end Rule30.Penta.Triad
