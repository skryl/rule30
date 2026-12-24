import Rule30.QueueDialBeaconPath

/-! The scheduled alarm requires only the physical row and the
program. Its first and only startup signal is a single raw cell.
All later data contacts remain externally scheduled. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
open Pulse (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 650000

variable (p : CTS.Program) (w : Word)

theorem vacant (e : w=[]) (n t : Nat)
    (h : (∃q,path p (code.row w) (delay w) n t q) ∨ ∃r,Pin.here p w n t r) :
    n=0 ∧ t=4 := by
  induction n generalizing t with
  | zero =>
    rcases h with ⟨q,g,_⟩|⟨r,g,_⟩ <;> exact ⟨rfl,g⟩
  | succ n ih =>
    have no : Pin.sample (Pin.seed w) 4 (3*0)=none := by
      rw [Pin.input p w (Pin.initial p w)]
      change w.head?=none
      rw [List.head?_eq_none_iff]
      exact e
    rcases h with ⟨q,s,a,b,u,y,z,_⟩|⟨r,s,a,b,u,y,z,_⟩
    · obtain ⟨rfl,rfl⟩ := ih s (.inl ⟨a,y⟩)
      rw [read] at z
      exact False.elim (Option.noConfusion (no.symm.trans z))
    obtain ⟨rfl,rfl⟩ := ih s (.inr ⟨a,y⟩)
    exact False.elim (Option.noConfusion (no.symm.trans z))

theorem reached (n t : Nat) :
    (∃q,path p (code.row w) (delay w) n t q) ↔ ∃r,Pin.here p w n t r := by
  by_cases g : w=[]
  · constructor
    · intro e
      obtain ⟨rfl,rfl⟩ := vacant p w g n t (.inl e)
      exact ⟨_,rfl,rfl⟩
    intro e
    obtain ⟨rfl,rfl⟩ := vacant p w g n t (.inr e)
    exact ⟨_,rfl,initial _⟩
  constructor
  · rintro ⟨q,y⟩
    exact ⟨q.width,(route p w g n t _).mp ⟨q,y,rfl⟩⟩
  rintro ⟨r,f⟩
  obtain ⟨q,y,_⟩ := (route p w g n t r).mpr f
  exact ⟨q,y⟩

def report (x : Row) (n a : Nat) :=
  ∃d t,trigger x d ∧ (∃q,path p x d n t q) ∧ sample x d t (3*n)=none ∧ a=d+t

def halts (x : Row) := ∃n a,report p x n a

theorem correspondence (n a : Nat) :
    report p (code.row w) n a ↔
      ∃t,Pin.report p (Pin.seed w) w.length n t ∧ a=delay w+t := by
  constructor
  · rintro ⟨d,t,e,z,f,y⟩
    obtain rfl := (starts w d).mp e
    rw [read] at f
    exact ⟨t,⟨(reached ..).mp z,(Pin.paired ..).mpr f⟩,y⟩
  rintro ⟨t,⟨z,f⟩,y⟩
  exact ⟨_,t,(starts ..).mpr rfl,(reached ..).mpr z,by rw [read];exact (Pin.paired ..).mp f,y⟩

theorem unique {n a m b : Nat} (h : report p (code.row w) n a)
    (g : report p (code.row w) m b) : n=m ∧ a=b := by
  obtain ⟨t,q,rfl⟩ := (correspondence ..).mp h
  obtain ⟨u,r,rfl⟩ := (correspondence ..).mp g
  obtain ⟨e,rfl⟩ := Pin.unique p w q r
  exact ⟨e,rfl⟩

theorem exactAlarm : halts p (code.row w) ↔ Pin.halts p w := by
  constructor
  · rintro ⟨n,a,h⟩
    obtain ⟨t,q,_⟩ := (correspondence ..).mp h
    exact ⟨t,n,q⟩
  rintro ⟨t,n,g⟩
  exact ⟨n,_,(correspondence ..).mpr ⟨t,g,rfl⟩⟩

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    halts Penta.Fixed.source (code.row (Penta.CM.input p s)) ↔ Two.CM.Terminates p s :=
  (exactAlarm ..).trans (Pin.fixed p s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
