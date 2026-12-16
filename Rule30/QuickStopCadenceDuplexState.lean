import Rule30.QuickStopCadenceDuplex

/-! A local transition proof over the 16 possible moving suffixes. The head is always one raw cell and every wait is an integer number of oscillator periods. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duplex

open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Watched.Control.Motion.Vault.Ray (walk)

abbrev Node := Fin 16
def tag (i : Node) := [0x505,0x6ed,0x526,0x507,0x6ee,0x511,0x525,0x6c5,
  0x510,0x6dc,0x527,0x6c7,0x534,0x6eb,0x521,0x6c2][i.val]?.getD 0

def follow (i : Node) : Node :=
  if i.val=5 then 3 else ⟨(i.val+1)%16,by omega⟩

def visible (i : Node) := packed (tag i)
def cfg (i : Node) := decode (visible i)
def span (i : Node) := 11*beats (visible i)
def Matches (c d : Cfg) := c.phase=d.phase ∧ c.tape=d.tape
instance (c d : Cfg) : Decidable (Matches c d) := by unfold Matches;infer_instance

theorem eq_cfg {c d : Cfg} (m : Matches c d) : c=d := by
  cases c;cases d;simp only [Matches] at m;simp [m.1,m.2]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem transitions : ∀ i : Node,(cfg i).tape≠[] →
    walk (tag i) (span i)=tag (follow i) ∧
    Matches (CTS.next (cfg i)) (cfg (follow i)) ∧
    (cfg i).tape=head (visible i)::(cfg i).tape.tail ∧
    (cfg (follow i)).tape=(cfg i).tape.tail++append (visible i) ∧
    0<span i ∧ span i≤308 := by decide +kernel

def Rel (x : Row) (s : Int) (c : Cfg) := ∃ i : Node, Top x s (tag i) ∧ c=cfg i
def width (p : Pins) := 11*beats p
def contact (x : Row) (s : Int) (t : Nat) := read (run x t) (s+↑t)

def date (x : Row) (s : Int) : Nat → Nat
  | 0 => 0
  | j+1 => let t := date x s j
           t + width (contact x s t)

variable {x : Row} {s : Int} {c : Cfg} {n : Nat}

theorem Rel.readout (r : Rel x s c) : decode (read x s)=c := by
  obtain ⟨i,h,rfl⟩ := r
  rw [read_top h];rfl

theorem Rel.step (r : Rel x s c) (h : ¬CTS.halted c) :
    let p := read x s
    c.tape=head p::c.tape.tail ∧
    (CTS.next c).tape=c.tape.tail++append p ∧
    0<width p ∧ width p≤308 ∧
    Rel (run x (width p)) (s+↑(width p)) (CTS.next c) := by
  obtain ⟨i,v,rfl⟩ := r
  obtain ⟨f,b,y,z,m,l⟩ := transitions i h
  dsimp only
  rw [read_top v,eq_cfg b]
  refine ⟨y,z,m,l,follow i,?_,rfl⟩
  have q := shifted v (span i)
  rw [f] at q
  exact q

def before (c : Cfg) (n : Nat) := ∀j<n, ¬CTS.halted (iterateSource CTS.next c j)

theorem advance (c : Cfg) (k : Nat) :
    iterateSource CTS.next c (k+1)=CTS.next (iterateSource CTS.next c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (CTS.next c)

theorem Rel.visit (r : Rel x s c) (h : before c n) :
    Rel (run x (date x s n)) (s+↑(date x s n)) (iterateSource CTS.next c n) := by
  induction n with
  | zero => simpa [date,iterateSource,run] using r
  | succ n ih =>
    have g := ((ih (fun i e => h _ (by omega))).step (h n (by omega))).2.2.2.2
    rw [date,advance,run_add,Int.natCast_add,←Int.add_assoc]
    exact g

theorem Rel.recover (r : Rel x s c) (h : before c n) :
    decode (contact x s (date x s n))=iterateSource CTS.next c n :=
  (r.visit h).readout

end Rule30.Quick.Stop.Free.Port.Cadence.Duplex
