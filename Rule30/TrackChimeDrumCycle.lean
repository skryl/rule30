import Rule30.TrackChimeDrumCost

/-! A controller that never consumes a timestamp or a column.
Its cyclic table is fixed. Outgoing bits are fed one by one through
the same delay operation as the starting input. -/
namespace Rule30.TrackChime.Drum
open HiddenTile.Ivy.Fifo (Word cursor)
set_option Elab.async false
set_option maxHeartbeats 400000

structure Reply where
  first : Bool
  middle : Bool
  q : Nat
  world : Scene

def Reply.answer (r : Reply) := Ray.decode r.first r.middle (bit r.world)

def poll (q : Nat) (z : Scene) : Reply :=
  let a := repeatDelay 14 q (arm z)
  let b := repeatDelay 2 a.1 a.2
  let d := repeatDelay 2 b.1 b.2
  ⟨bit a.2,bit b.2,d.1,d.2⟩

theorem contacts (q : Nat) (z : Scene) : poll q z=
    ⟨bit (wait (arm z) (14*q)),bit (wait (arm z) (16*q)),q,wait (arm z) (18*q)⟩ := by
  simp only [poll,total,plus,show 14*q+2*q=16*q by omega,show 16*q+2*q=18*q by omega]

structure Device (p : CTS.Program) where
  mode : Fin p.size
  q : Nat
  u : Nat
  world : Scene

variable (p : CTS.Program)

def ready (w : Word) (unit : Nat) (x : Row) : Device p :=
  let v := write w unit ⟨x,Ray.east 0 (-1)⟩
  let h := repeatDelay 76 unit v.2
  ⟨⟨0,p.positive⟩,h.1,v.1,h.2⟩

def rotate (k : Fin p.size) : Fin p.size := ⟨(k.val+1)%p.size,Nat.mod_lt _ p.positive⟩

def observe (d : Device p) := poll d.q d.world

def advance (d : Device p) : Device p :=
  let r := observe p d
  let v := stretch (work r.answer) r.q r.world
  let u := write (send (p.rules d.mode) r.answer) d.u v.2
  ⟨rotate p d.mode,v.1,u.1,u.2⟩

def cycle (d : Device p) : Nat → Device p
  | 0 => d
  | i+1 => advance p (cycle d i)

theorem turns (i : Nat) : rotate p (cursor p i)=cursor p (i+1) := by
  apply Fin.ext
  change (i%p.size+1)%p.size=(i+1)%p.size
  exact Nat.mod_add_mod _ _ _

theorem built (w : Word) (q : Nat) (x : Row) :
    ready p w q x=
      ⟨cursor p 0,q,tail q w,wait ⟨x,Ray.east 0 (-1)⟩ (arrival q w)⟩ := by
  have f : (⟨0,p.positive⟩ : Fin p.size)=cursor p 0 := Fin.ext (Nat.zero_mod _).symm
  simp only [ready,written,total,plus,tail,arrival,Nat.add_mul,f,Nat.add_comm (value w*q)]

theorem driven (d : Device p) :
    let a := (observe p d).answer
    let b := send (p.rules d.mode) a
    advance p d=⟨rotate p d.mode,8*d.q,8^b.length*d.u,
      wait (arm d.world) (18*d.q+(work a+1)*d.q+value b*d.u)⟩ := by
  simp only [advance,observe,contacts,expanded,written,plus]

end Rule30.TrackChime.Drum
