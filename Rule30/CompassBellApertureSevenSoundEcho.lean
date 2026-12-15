import Rule30.CompassBellApertureSevenSoundOscillator

/-! A two-sample detector on one fixed site. Every first hit at
phase eleven has the same effect on the column seven sites west,
independently of every eastern cell beyond the hit. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Echo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)

def pulse (t : Nat) := (0x156d:Nat).testBit (t%13)
def low (x : Row) := x (-7)=false ∧ step x (-7)=false
def hears (x : Row) := ∃t,low (run x t)
def steady (x : Row) := ∀t,run x t (-7)=pulse t

structure Error (x : Row) (t : Nat) : Prop where
  delay : 13≤t
  before : ∀i<t,run x i (-7)=pulse i
  high : pulse t=true
  pair : low (run x (t-1))

variable {x : Row} {t : Nat}

private theorem table (h : Lower x 0 11) (g : alarm.fires x) :
    ∃z : Fin 64,Has x (-21) 29 (join 1 23 0x568746 z.val) := by
  have f : ∀i : Fin 22,(0x568746:Nat).testBit i.val=Canal.ground 11 (21-i.val) :=
    by decide +kernel
  have s : Has x (-21) 23 0x568746 := by
    intro i l
    by_cases e : i<22
    · rw [show (-21:Int)+↑i=0-↑(21-i:Nat) by omega,h]
      exact f ⟨i,e⟩
    rw [show i=22 by omega]
    exact ((alarm_iff _).mp g).2.symm
  let word := fun i : Nat => x ((-21:Int)+↑(23:Nat)+↑i)
  have a : Has x ((-21:Int)+↑(23:Nat)) 6 (Plan.Packed.pack word 6) := by
    intro i l
    rw [Plan.Packed.pack_bit,decide_eq_true l,Bool.true_and]
  exact ⟨⟨Plan.Packed.pack word 6,pack_lt word 6⟩,s.append a⟩

set_option maxHeartbeats 1200000 in
private theorem clocked : ∀z : Fin 64,∀u : Fin 15,
    (Packet.evolve (join 1 23 0x568746 z.val) u.val).testBit (14-u.val)=
      (if u.val=14 then false else pulse (11+u.val)) := by decide +kernel

def triple : Detector := ⟨-8,[false,false,false],by decide⟩

theorem spatial (h : Lower x 0 11) (g : alarm.fires x) :
    triple.fires (run x 13) := by
  have f : ∀ z : Fin 64,∀i : Fin 3,
      (Packet.evolve (join 1 23 0x568746 z.val) 13).testBit i.val=false := by decide +kernel
  obtain ⟨z,e⟩ := table h g
  have a := e.after (m:=3) 13 (by decide)
  intro i
  rw [show triple.pattern.get i=false by
    rcases i with ⟨i,l⟩;change i<3 at l
    match i with
    | 0 | 1 | 2 => rfl
    | _+3 => omega]
  exact (a i.val i.isLt).symm.trans (f z ⟨i.val,i.isLt⟩)

theorem double (h : triple.fires x) : low x := by
  have a : x (-8)=false := h ⟨0,by decide⟩
  have b : x (-7)=false := h ⟨1,by decide⟩
  have c : x (-6)=false := h ⟨2,by decide⟩
  refine ⟨b,?_⟩
  change localRule (x (-8)) (x (-7)) (x (-6))=false
  rw [a,b,c];rfl

theorem response (h : Lower x 0 11) (g : alarm.fires x) (i : Nat) (l : i≤14) :
    run x i (-7)=(if i=14 then false else pulse (11+i)) := by
  obtain ⟨z,e⟩ := table h g
  have a := e.after (m:=15-i) i (by omega)
  have v := a (14-i) (by omega)
  rw [show (-21:Int)+↑i+↑(14-i:Nat)= -7 by omega] at v
  exact v.symm.trans (clocked z ⟨i,by omega⟩)

theorem normal (h : Lower x 0 t) : x (-7)=pulse t := h 7

theorem never (i : Nat) : pulse i=false → pulse (i+1)=true := by
  have g : ∀j : Fin 13,pulse j.val=false → pulse (j.val+1)=true := by decide +kernel
  have a := g ⟨i%13,by omega⟩
  simp only [pulse,Nat.mod_mod,show (i%13+1)%13=(i+1)%13 by omega] at a
  exact a

theorem fundamental (n : Nat) (l : 0<n) (u : n<13) :
    ∃ j<13,pulse j≠pulse (j+n) := by
  have g : ∀ k : Fin 13,k.val≠0 → ¬∀ j : Fin 13,pulse j.val=pulse (j.val+k.val) :=
    by decide +kernel
  apply Classical.byContradiction;intro a
  apply g ⟨n,u⟩ (Nat.ne_of_gt l)
  intro j;apply Classical.byContradiction;intro q
  exact a ⟨j.val,j.isLt,q⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Echo
