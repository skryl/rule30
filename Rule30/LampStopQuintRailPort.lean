import Rule30.GridRevisitClockRailCounterRestartScript
import Rule30.LampStopQuintPin

/-!
A 19-site word takes seven ticks to put the zero test of a
clock-rail counter into the canonical Quint register. The entire
unused western continuation can be specified independently.
Conversely, six ticks from Quint expose a complemented marker
with six common preceding trits. This can start another counter.
-/
namespace Rule30.LampStop.Quint.RailPort
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Grid.Revisit.ClockRail.Machine
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def head (b : Bool) : Nat := if b then 4498 else 4482
def sync : Nat := 0x560ee
def after : Trace := [hot,warm,hot,warm,hot,warm,hot]
def drive (s : Tape) := Rec.concat sync.testBit 19 (Repeat.unscan after s)
def recent (a z : Bool) := ((Guard.front a z).take 7).reverse
def aligned (b : Bool) (s : Tape) := Rec.concat (head b).testBit 14 s

variable {x s : Tape} {i n : Nat} {a b : Bool}

theorem head_read (b : Bool) (i : Fin 14) :
    (head b).testBit i.val=(initial (branch b)).bits.testBit (13-i.val) := by
  revert b i
  decide +kernel

private theorem source (h : Primed x n pulse (15*i) (Turn.lead a)) :
    trace (steps x 7) n 7=recent a (i==0) := by
  have f := Guard.source h
  generalize (i==0)=z at *
  have l (a z : Bool) :
      Guard.front a z=(recent a z).reverse++(Guard.front a z).drop 7 := by
    rw [recent,List.reverse_reverse,List.take_append_drop]
  rw [l] at f
  have u := (Live.split f).1
  have v : (recent a z).length=7 := by cases a <;> cases z <;> rfl
  change trace (steps x (recent a z).length) n (recent a z).length=recent a z at u
  rwa [v] at u

theorem leave (h : Restart.At x n (i,a) (drive s)) :
    drop (steps x 7) (n+5)=aligned (i==0) s := by
  rcases h with ⟨l,h,d⟩
  change Primed x n pulse (15*i) (Turn.lead a) at h
  obtain ⟨w,g⟩ := Stage.unpack d
  have z (a z : Bool) : examine 17 sync (pulse.take 4) (Guard.front a z) after=true :=
    by cases a <;> cases z <;> decide +kernel
  have p : trace (steps x 7) (n+19) 7=after := by
    have e := examine_ok l w h.incoming (Guard.source h) (z _ _)
    exact e.trans (by rfl)
  have t : drop (steps x 7) (n+19)=s := by rw [Repeat.before,p,g,Repeat.packed]
  have port (a z : Bool) (u : Fin 14) :
      (Repeat.manyBits (recent a z) sync).testBit (5+u.val)=(head z).testBit u.val := by
    revert a z u
    decide +kernel
  funext u
  rw [aligned,Rec.concat]
  split
  · rename_i q
    rw [Rec.split,Repeat.before,source h]
    unfold drop
    rw [Counter.fillLocalMany (x:=fun j=>x (n+j)) (y:=sync.testBit) w _
      (5+u) (by omega),Repeat.many_ok]
    exact port a _ ⟨u,q⟩
  rename_i q
  have r := congrFun t (u-14)
  rwa [drop,show n+19+(u-14)=n+5+u by omega] at r

def entry : Trace := [cold,cold,hot,cold,hot,warm]
def send (s : Tape) := Repeat.unscan entry (Renew.adapter .flip s)

private theorem emitted (l : 2≤n) (h : Window x n 14 (head b).testBit) :
    trace (steps x 6) (n+14) 6=entry ∧ steps x 6 (n+13)=(!b) := by
  have q (b : Bool) :
      free 12 (Range.pack (head b) 12) (entry.reverse++[if b then warm else hot])=true := by
    cases b <;> decide +kernel
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm 2 m] at h ⊢
  obtain ⟨v,r⟩ := Live.split (free_ok (Range.inside (l:=12) h) (q _))
  change trace (steps x 6) (m+2+14) 6=entry at v
  have z : state (push (steps x 6)) (m+2+14)=(if b then warm else hot) :=
    (future_cons.mp r).1
  refine ⟨v,?_⟩
  have e := congrFun (RingScan.recover (steps x 6)) (m+2+13)
  change (state (push (steps x 6)) (m+2+14)).bit=_ at e
  rw [←e,z]
  cases b <;> rfl

theorem expose (l : 2≤n) (d : drop x n=aligned b (send s)) :
    steps x 6 (n+13)=(!b) ∧ drop (steps x 6) (n+14)=Renew.adapter .flip s := by
  obtain ⟨h,g⟩ := Stage.unpack d
  have u := emitted l h
  refine ⟨u.2,?_⟩
  rw [Repeat.before,u.1,g,send,Repeat.packed]

theorem enter (l : 2≤n) (d : drop x n=aligned b (send s)) :
    Restart.At (steps x 10) (n+33) (0,b) s := by
  obtain ⟨p,q⟩ := expose l d
  have r := Renew.release (n:=n+13) (by omega) q
  rw [p,show Renew.Op.flip.eval (!b)=b by cases b <;> rfl,←steps_add] at r
  exact ⟨by omega,r⟩

end Rule30.LampStop.Quint.RailPort
