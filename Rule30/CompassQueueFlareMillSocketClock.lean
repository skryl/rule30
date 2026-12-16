import Rule30.CompassQueueFlareMillSocketPulse

/-!
The single-site receiver uses every tick. Before the unique decision
both its raw clock and its first double zero are determined. Waiting
uses a protected orbit with no bound on the duration.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Socket
open Packet (Has evolve)
set_option Elab.async false

def Ready (x : Row) (k : Nat) :=
  ∀ t : Nat,∀ j<base k+43,run x t j=bit (38+j+39*↑t)

def clock (t : Nat) := bit (40+39*↑t)
def deadline (k : Nat) := 50+572*k
def Quiet (f : Nat → Bool) := ∀ t,f t=clock t
def Hit (f : Nat → Bool) (D : Nat) :=
  (∀ t<D,f t=clock t) ∧ f D=false ∧ clock D=true ∧ 1≤D ∧ clock (D-1)=false

def branch (x : Row) (k : Nat) (z a b c : Bool) := change (load x k z a b) k c
def column (x : Row) (k : Nat) (z a b c : Bool) :=
  splice (trace (load x k z a b) 2) (trace (branch x k z a b c) 2) 15

variable {x : Row} {k n m t D : Nat} {z a b c : Bool} {f g : Nat → Bool}

theorem cycle (t r : Nat) : clock (11*r+t)=clock t := by
  unfold clock;exact same (by omega)

theorem untouched (l : 1≤t) : clock (t-1)=true ∨ clock t=true := by
  have q := Column.uninterrupted (z:=38+39*↑(t-1:Nat)) (by omega)
  unfold Column.idle at q
  rw [show (38+39*↑(t-1:Nat)+2:Int)=40+39*↑(t-1:Nat) by omega,
    show (38+39*↑(t-1:Nat)+39+2:Int)=40+39*↑t by omega] at q
  exact q

theorem Quiet.absent (q : Quiet f) (t : Nat) : ¬double f t := by
  rintro ⟨l,h,g⟩
  rw [q _] at h g
  rcases untouched l with a|a <;> simp_all

theorem Hit.first (s : Hit f D) : First (double f) D := by
  have e := s.2.2.2.1
  constructor
  · exact ⟨e,(s.1 _ (by omega)).trans s.2.2.2.2,s.2.1⟩
  rintro j l ⟨p,b,d⟩
  rw [s.1 _ (by omega)] at b d
  rcases untouched p with a|a <;> simp_all

theorem Ready.opened (h : Ready x k) : Open x k := by
  intro j l
  have u := h 0 _ l
  rw [run] at u
  rw [u];exact same (by unfold base;omega)

theorem Ready.keep (h : Ready x k) (r : Nat) : Ready (run x (11*r)) k := by
  intro t j l
  rw [←run_add,h _ _ l];exact same (by omega)

theorem Ready.west (h : Ready x k) (l : n≤k) : Ready x n :=
  fun t j u => h t j (by unfold base at *;omega)

theorem Ready.next (h : Ready x k) (e : output z a b c=false) (l : m<k) (r : Nat) :
    Ready (run (branch x k z a b c) (7+11*r)) m := by
  by_cases g : touched a b c=true
  · intro t j u
    rw [branch,←run_add,show 7+11*r+t=1+(6+11*r+t) by omega,
      h.opened.keep e g (by unfold base at *;omega)]
    exact same (by omega)
  have w : a=false ∧ b=false ∧ c=false := by simpa [touched,and_assoc] using g
  obtain ⟨rfl,rfl,rfl⟩ := w
  rw [branch,h.opened.unchanged,change,if_neg (by decide),←run_add,
    show 15+(7+11*r)=11*(2+r) by omega]
  exact (h.keep _).west (by omega)

set_option maxHeartbeats 3000000 in
private theorem near : ∀ z a b c : Bool,∀ t : Fin 18,
    (evolve (amended z a b c) t.val).testBit (29-t.val)=clock (15+t.val) := by
  decide +kernel

theorem Open.early (h : Open x k) (z a b c : Bool) (l : t<33) :
    column x k z a b c t=clock t := by
  rw [column,splice]
  split
  · rw [trace,Cut.baseRun (h.west z a b) t _ (by unfold base;omega),clock]
    exact same (by unfold base;omega)
  obtain ⟨u,rfl⟩ : ∃ u : Nat,t=15+u := ⟨t-15,by omega⟩
  rw [Nat.add_sub_cancel_left,trace,branch]
  by_cases w : k=0
  · subst k
    have y := ((h.amended z a b c).after u (m:=64-2*u) (by omega)) (29-u) (by omega)
    rw [show base 0-36+↑u+↑(29-u:Nat)=2 by unfold base;omega] at y
    rw [←y]
    exact near z a b c ⟨u,by omega⟩
  rw [Cut.baseRun (h.before z a b c) u _ (by unfold base;omega),clock]
  exact same (by unfold base;omega)

theorem Ready.silent (h : Ready x k) (e : output z a b c=false) :
    Quiet (column x k z a b c) := by
  intro t
  by_cases l : t<33
  · exact h.opened.early _ _ _ _ l
  rw [column,splice,if_neg (by omega),trace,branch]
  by_cases g : touched a b c=true
  · rw [show t-15=1+(t-16) by omega,h.opened.keep e g (by unfold base;omega),
      show 16+(t-16)=t by omega];rfl
  have w : a=false ∧ b=false ∧ c=false := by simpa [touched,and_assoc] using g
  obtain ⟨rfl,rfl,rfl⟩ := w
  rw [h.opened.unchanged,change,if_neg (by decide),←run_add,Nat.add_sub_of_le (by omega),
    h _ _ (by unfold base;omega)];rfl

theorem Open.alarm (h : Open x k) (e : output z a b c=true) :
    Hit (column x k z a b c) (deadline k) := by
  have pos : 1≤deadline k := by unfold deadline;omega
  have stop : clock (deadline k)=true := by
    rw [clock,same (j:=40+39*50) (by unfold deadline;omega)];decide
  have pen : clock (deadline k-1)=false := by
    rw [clock,same (j:=40+39*49) (by unfold deadline;omega)];decide
  have jump (t : Nat) (l : 33≤t) :
      column x k z a b c t=run (branch x k z a b c) (18+(t-33)) 2 := by
    rw [column,splice,if_neg (by omega),trace,show t-15=18+(t-33) by omega]
  refine ⟨?_,?_,stop,pos,pen⟩
  · intro t l
    by_cases u : t<33
    · exact h.early _ _ _ _ u
    rw [jump t (by omega),branch]
    have w := h.flight e (t-33)
    by_cases g : t=deadline k-1
    · rw [g,pen]
      exact Column.contact (h.flight e _) (by unfold deadline flightTime;omega)
    rw [Column.incoming w (by unfold deadline at l g;unfold flightTime;omega),Column.idle,clock]
    exact same (by unfold Column.offset site;omega)
  rw [jump _ (by unfold deadline;omega),branch]
  exact Column.contact (h.flight e _) (by unfold deadline flightTime;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Socket
