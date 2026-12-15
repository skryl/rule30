import Rule30.CompassTrestleCommand

/-!
A full Queue observer with bounded-speed motions and finite colours.
The desk indices record the physical chronology of a run and are never
read. A controller still receives coincidences and distant sample bits.
These external synchronized observers are not local Rule 30 halting words.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trestle

open Queue (launch data code budget)
open Queue.Echo (Test verdict atEnd atMark)
open Pulse (Word)
open CTS (Program Config next initial halted)
open ForwardBounce (Desk State)
open ForwardLocal (System Active serial)
open ForwardSlice (Device device)

def Seen (d : Nat) (test : Test) (x : State) (u : Bank) :=
  ∃ bit b z, Read d x.front u bit b z ∧ test x.slot bit

inductive Reports (d : Nat) (a : Desk) (v : Bank) (table : Device) (test : Test) :
    State → Bank → Prop
  | read {x u} : Seen d test x u → Reports d a v table test x u
  | follow {x u y z} : Command d a v table x u y z →
      Reports d a v table test y z → Reports d a v table test x u

def initialBank (d : Nat) : Bank := home d 0 0

def alarm (size d : Nat) (x : Row) (test : Test) :=
  let a := ForwardBounce.start d x
  let v := initialBank d
  ∃ t, Prime d a v t ∧
    Reports d a v (serial size d x) test ⟨ForwardBounce.coast d a t,0⟩ v

variable {d : Nat} {a : Desk} {v u : Bank} {Ready : Desk → Prop}
  {w : Word} {p : Program} {x : State} {f : Config p} {test : Test}

theorem starting (d : Nat) :
    initialBank d=⟨budget d 1,0,0,-(budget d 1:Int),⟨1,by decide⟩⟩ := by
  simp [initialBank,home,period,tint]

theorem sound (s : System d w a Ready) (g : On w d Ready a v)
    (h : Active w Ready x f) (l : On w d Ready x.front u)
    (q : Reports d a v (device p) test x u) :
    ForwardLocal.Reports d a (device p) test x := by
  induction q generalizing f with
  | read m =>
    obtain ⟨bit,b,_,i,e⟩ := m
    exact .read ⟨bit,b,(l.read s.fast i).1,e⟩
  | follow m _ ih =>
    obtain ⟨i,e⟩ := advance s g h l m
    exact .follow i (ih (s.advance h i) e)

theorem complete (s : System d w a Ready) (g : On w d Ready a v)
    (h : Active w Ready x f) (l : On w d Ready x.front u)
    (q : ForwardLocal.Reports d a (device p) test x) :
    Reports d a v (device p) test x u := by
  induction q generalizing f u with
  | read m =>
    obtain ⟨bit,b,i,e⟩ := m
    obtain ⟨_,k,_⟩ := l.loadRead s.fast i
    exact .read ⟨bit,b,_,k,e⟩
  | follow m _ ih =>
    obtain ⟨_,i,e⟩ := load s g h l m
    exact .follow i (ih (s.advance h m) e)

theorem correct (p : Program) (w : Word) (test : Test) :
    Halts next (verdict test) (initial p w) ↔
      alarm p.size (data p).length ((code p).row w) test := by
  let d := (data p).length
  let x := (code p).row w
  let a := ForwardBounce.start d x
  let on := ForwardLocal.Live p (Queue.Echo.rows d x) (launch 0 w)
  obtain ⟨f,g⟩ := ForwardLocal.equipped p w
  have s : System d w a on := ⟨f,g,rfl,rfl⟩
  have k : On w d on a (initialBank d) := by
    refine ⟨g,by rw [s.initial];omega,0,?_,by simp,?_⟩
    · rw [s.origin];exact positive d 0
    rw [s.origin];rfl
  obtain ⟨t,m,z⟩ := s.prime
  have y := ForwardBounce.point_depth false 0 w
  have j := ForwardBounce.point_depth true 0 w
  change launch 0 w+t=ForwardBounce.point true 0 w at z
  rw [←s.first] at y
  rw [←z] at j
  have q := k.move s.fast y (Nat.le_of_lt m.forward) j (Nat.le_refl _)
  have h : Active w on ⟨ForwardBounce.coast d a t,0⟩ (initial p w) :=
    ⟨rfl,q.1,0,Fin.ext (by simp [initial,Queue.phase]),Nat.le_refl _,z⟩
  rw [alarm,ForwardLocal.table,ForwardTandem.loaded]
  constructor
  · intro e
    exact ⟨t,(k.prime s.fast).mpr m,complete s k h q (ForwardLocal.complete s h e)⟩
  rintro ⟨t',b,u⟩
  obtain rfl := m.unique f ((k.prime s.fast).mp b)
  exact ForwardLocal.sound s h (sound s k h q u)

theorem ordinary (p : Program) (w : Word) :
    Halts next halted (initial p w) ↔
      alarm p.size (data p).length ((code p).row w) atEnd := by
  rw [←correct]
  simp [Halts,verdict,atEnd,halted]

theorem marked (p : Plan.Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      alarm p.prog.size (data p.prog).length ((code p.prog).row w) (atMark p.mark.val) := by
  rw [←correct]
  simp [Halts,verdict,atMark,Plan.Target.marked,Fin.ext_iff]

end Rule30.Rotor.Front.Pair.Compass.Trestle
