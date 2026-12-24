import Rule30.QueueDialPinRovePath
import Rule30.QueueDialBeaconSeed

/-! Scan the physical row starting from a stationary one-cell trigger. The receiver is given only the table and sensor readings. Its widths remain unbounded external registers. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def pulse (p : CTS.Program) (x : Row) (k n a : Nat) :=
  ∃t r z u, walk p x k n t r z ∧
    result (2^(3*n)) z (frame x t) none u ∧ a=t+2^(3*n)*8

def ring (p : CTS.Program) (x : Row) (n a : Nat) :=
  ∃d k t,Beacon.trigger x d ∧ 2^(3*k)=max 1 (2*d) ∧
    pulse p (run x d) k n t ∧ a=d+t

def fires (p : CTS.Program) (x : Row) := ∃n a,ring p x n a

variable (p : CTS.Program) (w : Word)

theorem transition (n a : Nat) :
    pulse p (seed w) w.length n a ↔
    ∃s,report p (seed w) w.length n s ∧ a=s+2^(3*n)*12 := by
  constructor
  · rintro ⟨t,r,z,u,h,g,rfl⟩
    obtain ⟨s,q,rfl,rfl⟩ := (route p w n _ _ _).mp h
    have f := ((selected p w q none u).mp g).1
    exact ⟨s,⟨⟨_,q⟩,(paired ..).mpr f.symm⟩,by unfold start;omega⟩
  rintro ⟨s,⟨⟨r,q⟩,g⟩,rfl⟩
  exact ⟨_,_,_,_,(route p w _ _ _ _).mpr ⟨s,q,rfl,rfl⟩,
    (selected p w q _ _).mpr ⟨((paired ..).mp g).symm,rfl⟩,by unfold start;omega⟩

theorem scale (k : Nat) : 2^(3*k)=max 1 (2*Beacon.delay w) ↔ k=w.length := by
  have z : max 1 (2*Beacon.delay w)=2^(3*w.length) := by
    by_cases h : w=[]
    · subst w;decide
    rw [Beacon.doubles w h,Nat.max_eq_right (Nat.two_pow_pos _)]
  rw [z]
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  rcases Nat.lt_trichotomy (3*k) (3*w.length) with g|g|g
  · exact False.elim ((Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr g)) e)
  · omega
  exact False.elim ((Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr g)) e.symm)

theorem received (n a : Nat) :
    ring p (Beacon.code.row w) n a ↔
    ∃s,report p (seed w) w.length n s ∧ a=Beacon.delay w+(s+2^(3*n)*12) := by
  constructor
  · rintro ⟨d,k,t,h,g,f,rfl⟩
    obtain rfl := (Beacon.starts ..).mp h
    obtain rfl := (scale ..).mp g
    rw [Beacon.ready] at f
    obtain ⟨s,q,rfl⟩ := (transition p w n _).mp f
    exact ⟨_,q,rfl⟩
  rintro ⟨s,q,rfl⟩
  refine ⟨_,_,_,(Beacon.starts ..).mpr rfl,(scale ..).mpr rfl,?_,rfl⟩
  rw [Beacon.ready]
  exact (transition p w n _).mpr ⟨s,q,rfl⟩

theorem once {n m a b : Nat} (x : ring p (Beacon.code.row w) n a)
    (y : ring p (Beacon.code.row w) m b) : n=m ∧ a=b := by
  obtain ⟨s,g,rfl⟩ := (received ..).mp x
  obtain ⟨t,h,rfl⟩ := (received ..).mp y
  obtain ⟨rfl,rfl⟩ := unique p w g h
  exact ⟨rfl,rfl⟩

theorem alarm : fires p (Beacon.code.row w) ↔ halts p w := by
  constructor
  · rintro ⟨n,a,f⟩
    obtain ⟨s,g,_⟩ := (received ..).mp f
    exact ⟨s,n,g⟩
  rintro ⟨s,n,q⟩
  exact ⟨n,_,(received ..).mpr ⟨s,q,rfl⟩⟩

theorem compiled (a : Two.CM.Table) (s : Two.CM.State) :
    fires Penta.Fixed.source (Beacon.code.row (Penta.CM.input a s)) ↔ Two.CM.Terminates a s :=
  (alarm ..).trans (fixed ..)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
