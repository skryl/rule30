import Rule30.WatchHeadCanalMeterResult

/-! A thirteen-tick queue receiver. A high at site 1 is now
a complete release message. The first loss at the occupancy
site is the very tick on which the queue empties. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
open Packet

def Admitted (x : Row) := Lower x 0 11 ∧
  (x 1=true ∨ ∃z∈[14,22,30],Has x 1 5 z)

def tape (x : Row) := bits (x (-11)) (x (-7)) (x (-6)) (x (-2))
def wait (x : Row) := if x (-7) then 6 else 7
def update (x : Row) : List Bool :=
  (tape x).tail ++ (if !x (-7) && (tape x).headD false then [true,!x 1] else [])

def Command (y : Nat → Row) (t : Nat) :=
  tape (y (t+wait (y t)))=update (y t)

def Single (x : Row) (b : Bool) := tape x=[b] ∧ wait x=7
def Pair (x : Row) (b : Bool) := tape x=[true,b] ∧ wait x=6

def Lap (y : Nat → Row) (j : Nat) :=
  Single (y (13*j)) true ∧ y (13*j) 1=false ∧
    Pair (y (13*j+7)) true ∧ Single (y (13*j+13)) true

def Drain (y : Nat → Row) (j : Nat) :=
  Single (y (13*j)) true ∧ y (13*j) 1=true ∧ Pair (y (13*j+7)) false ∧
    Single (y (13*j+13)) false ∧ tape (y (13*j+20))=[]

def beat (r t : Nat) := ground (11+t) r
def alarm (y : Nat → Row) (t : Nat) :=
  4≤t ∧ y (t-4) (-11)=false ∧ y (t-3) (-11)=false ∧
    y (t-2) (-11)=true ∧ y (t-1) (-11)=false ∧ y t (-11)=false

def Struck (y : Nat → Row) (r t : Nat) :=
  (∀i<t,y i (-↑r)=beat r i) ∧ y t (-↑r)=false ∧ beat r t=true

def FirstAt (p : Nat → Prop) (t : Nat) := p t ∧ ∀i<t,¬p i

def Notified (y : Nat → Row) (j : Nat) :=
  Struck y 11 (13*j+20) ∧ FirstAt (alarm y) (13*j+20) ∧
    Struck y 26 (13*j+61) ∧ FirstAt (Meter.alarm y) (13*j+61)

def Active (x : Row) :=
  (∀j,Lap (run x) j) ∧ (∀i,run x i (-11)=beat 11 i ∧ run x i (-26)=beat 26 i) ∧
    ∀i,¬hit (run x i) 0 ∧ ¬alarm (run x) i ∧ ¬Meter.alarm (run x) i

def Released (x : Row) (j : Nat) :=
  First x 0 (13*j) ∧ (∀k<j,Lap (run x) k) ∧ Drain (run x) j ∧ Notified (run x) j

variable {x : Row} {y : Nat → Row} {t j : Nat} {b : Bool}

theorem singleton (p : Lower x 0 11) : Single x true := by
  have a : x (-11)=true := p 11
  have u : x (-7)=false := p 7
  have h : x (-6)=true := p 6
  simp [Single,tape,bits,wait,a,u,h]

private theorem pop (a : Single (y t) true)
    (d : Pair (y (t+7)) (!(y t 1))) : Command y t := by
  have g : y t (-7)=false := by
    have h := a.2
    unfold wait at h
    split at h
    · contradiction
    simp_all
  rw [Command,a.2,d.1,update,a.1,g]
  rfl

private theorem pair (a : Pair (y t) b) (d : Single (y (t+6)) b) : Command y t := by
  have g : y t (-7)=true := by
    have h := a.2
    unfold wait at h
    split at h
    · assumption
    contradiction
  rw [Command,a.2,d.1,update,a.1,g]
  rfl

theorem Lap.commands (a : Lap y j) : Command y (13*j) ∧ Command y (13*j+7) :=
  ⟨pop a.1 (by rw [a.2.1];exact a.2.2.1),
   pair a.2.2.1 (by rw [Nat.add_assoc];exact a.2.2.2)⟩

theorem Drain.commands (a : Drain y j) :
    Command y (13*j) ∧ Command y (13*j+7) ∧ Command y (13*j+13) := by
  obtain ⟨s,e,d,q,r⟩ := a
  refine ⟨pop s (by rw [e];exact d),pair d (by rw [Nat.add_assoc];exact q),?_⟩
  rw [Command,q.2,Nat.add_assoc,r,update,q.1]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
