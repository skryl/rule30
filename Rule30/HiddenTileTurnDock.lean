import Rule30.HiddenTileTurnPacket

/-! A common prelude and then one arbitrary bit suffice for
a fixed, always observed alarm. At contact every eastern
continuation of that single bit is allowed. The constructor
for the western half-row needs only the length and the prelude. -/
namespace Rule30.HiddenTile.Turn
open Ruler (frame)
open Buffer (center terminal endTime Final)
open Register (detector)
open Restart (under realized Past base)

def copy : Command := ⟨true,false⟩
def port (n : Nat) := center n+68

def dock (n : Nat) : Row := fun i =>
  if i<center n-69 then under tone (center n) 69 (terminal n) i
  else (packet copy).testBit (i-(center n-69)).toNat

def shell (n t : Nat) (c : Nat → Nat) := under c (port n) t (dock n)

def report (n d : Nat) := d+69+endTime n+1

variable {x : Row} {n t d : Nat} {b : Bool} {c : Nat → Nat}

theorem docked (h : ∀ i<port n, x i=dock n i) :
    Final (run x 69) n (x (port n)) := by
  have p : Pulse x (port n) (x (port n)) copy := by
    refine ⟨?_,rfl⟩
    intro i hi
    rw [h _ (by omega),dock,if_neg (by unfold port;omega),
      show (port n-137+↑i-(center n-69)).toNat=i by unfold port;omega]
  have w := p.signal
  rw [show port n-68=center n by unfold port;omega,show copy.action (x (port n))=x (port n) by
    simp [copy,Command.action]] at w
  refine ⟨w,?_⟩
  apply realized (d:=69) (t:=0) (c:=tone)
  · intro i hi
    rw [run,h _ (by unfold port;omega),dock,if_pos (by omega)]
  intro r l
  rw [Nat.zero_add,show center n-↑(69:Nat)-↑(0:Nat)=port n-137 by unfold port;omega]
  exact p.path.1 r l

theorem alarm (q : Final (run x (d+69)) n b)
    (m : 11*(d+69)+40≤10*n) (s : Nat) :
    detector.fires (run x s) ↔ s=report n d ∧ b=true := by
  unfold report
  by_cases l : s<d+69
  · exact iff_of_false (q.quiet m l) (by omega)
  let u := s-(d+69)
  rw [show s=d+69+u by unfold u;omega,run_add,q.correct (by omega)]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by omega,b⟩

theorem watch (p : ∀ i<port n-↑d, x i=shell n d c i)
    (g : ∀ t, t<d → Strip (frame x t) (port n-↑d) 2 (c t))
    (m : 11*(d+69)+40≤10*n) (s : Nat) :
    detector.fires (run x s) ↔
      s=report n d ∧ run x d (port n)=true := by
  apply alarm _ m
  rw [run_add]
  apply docked
  have h := realized (x:=x) (y:=dock n) (j:=port n) (d:=d) (t:=0) (c:=c) p (by
    intro r l
    rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero]
    exact g r l)
  rwa [Nat.zero_add] at h

theorem direct (p : ∀ i<port n, x i=dock n i) (m : 80≤n) (s : Nat) :
    detector.fires (run x s) ↔ s=report n 0 ∧ x (port n)=true := by
  exact alarm (d:=0) (docked p) (by omega) s

def extent (n d : Nat) := Buffer.amount n 0+69+d

theorem lower (n : Nat) : Past (dock n) (base (extent n 0)) := by
  have p : Past (terminal n) (base (Buffer.amount n 0)) := Buffer.west n []
  have q := p.underneath (j:=center n) (by unfold base center;omega) tone 69
  intro i hi
  rw [dock,if_pos (by unfold extent base at hi;unfold center;omega)]
  exact q _ (by unfold extent base at hi;unfold base;omega)

theorem finite (n d : Nat) (c : Nat → Nat) :
    Past (shell n d c) (base (extent n d)) := by
  have f := (lower n).underneath (j:=port n) (by unfold port center base;omega) c d
  rw [show base (extent n d)=base (extent n 0)-4*↑d by unfold extent base;omega]
  exact f

end Rule30.HiddenTile.Turn
