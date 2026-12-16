import Rule30.PentaSpliceBellGate

/-! Mount any finite Splice program on a stationary detector. The
only varying datum is the initial register bit. The program length
alone fixes all spatial origins, the opening and the first-hit date. -/
namespace Rule30.Penta.Splice.Bell
open Rule30.Two.Feedback.Five (Held packet)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false
variable {x y : Row} {a : Int} {k n : Nat} {d : Bool} {u v : Program}

def delay (n : Nat) := 65*n+4
def port (n : Nat) := Pin.place (delay n)
def due (n : Nat) := Pin.due (delay n)
def base (n : Nat) := port n+27*↑n-3
def center (n k : Nat) := base n-27*↑k
def focus (x : Row) (a : Int) : Row := fun i => x (i+a)

theorem translate (x : Row) (a : Int) (t : Nat) (i : Int) :
    run (focus x a) t i=run x t (i+a) := by
  simpa [focus,Int.sub_neg] using Recurrent.translate x t (-a) i

def install (u : Program) (d : Bool) (east : Row) : Row := fun i =>
  let j := i-base u.length
  if j<0 then load u wall j
  else if j<8 then (packet (state d)).testBit j.toNat
  else east (j-8)

def row (u : Program) (d : Bool) := install u d (fun _ => false)

def Ready (x : Row) (u : Program) (d : Bool) :=
  Held (focus x (base u.length)) (load u wall) (state d)

theorem ready (u : Program) (d : Bool) (east : Row) : Ready (install u d east) u d := by
  constructor
  · intro i l
    simp only [focus,install,Int.add_sub_cancel,if_pos l]
  intro i l
  simp only [focus,install,Int.zero_add,Int.add_sub_cancel,if_neg (by omega : ¬(i:Int)<0),
    if_pos (by omega : (i:Int)<8),Int.toNat_ofNat]

theorem register (u : Program) (d : Bool) (east : Row) (i : Int) :
    install u d east i=if i=7+base u.length then d else install u false east i := by
  have eq : i=7+base u.length ↔ i-base u.length=7 := by omega
  simp only [install,eq]
  generalize i-base u.length=j
  by_cases l : 0≤j ∧ j<8
  · obtain ⟨k,g,rfl⟩ : ∃k : Nat,k<8 ∧ j=↑k := ⟨j.toNat,by omega,by omega⟩
    rw [if_neg (by omega),if_pos (by omega)]
    have h : ∀d : Bool,∀k : Fin 8,(packet (state d)).testBit k.val=
        if k.val=7 then d else (packet (state false)).testBit k.val := by decide +kernel
    simp only [if_neg (by omega : ¬(k:Int)<0),if_pos (by omega : (k:Int)<8)]
    simpa [show (k:Int)=7 ↔ k=7 by omega] using h d ⟨k,g⟩
  rw [if_neg (by omega : j≠7)]
  by_cases e : j<0
  · rw [if_pos e,if_pos e]
  rw [if_neg e,if_neg e,if_neg (by omega),if_neg (by omega)]

theorem stage (h : Ready x (u++v) d) :
    Held (focus (run x (65*u.length)) (center (u++v).length u.length))
      (load v wall) (state (stateAt u d)) := by
  have g := chain (u:=u) (v:=v) h
  have z : walk (focus x (base (u++v).length)) u.length=
      focus (run x (65*u.length)) (center (u++v).length u.length) := by
    funext i
    rw [walk,translate,focus,center]
    congr 1
    omega
  rwa [z] at g

theorem finish (h : Held (focus (run x (65*n)) (center n n)) wall (state d)) :
    Pin.Port (run x (delay n)) (port n) ∧ run x (delay n) (port n)=d := by
  have e : center n n=port n-3 := by unfold center base;omega
  constructor
  · apply mapped
    intro j l
    have q := aperture h j l
    rwa [translate,←run_add,e,show j+(port n-3)=j+port n-3 by omega] at q
  have q := transfer h
  rwa [translate,←run_add,e,show 3+(port n-3)=port n by omega] at q

theorem send (h : Ready x u d) :
    Pin.Port (run x (delay u.length)) (port u.length) ∧
    run x (delay u.length) (port u.length)=stateAt u d := by
  apply finish
  have q := stage (u:=u) (v:=[]) (x:=x) (d:=d) (by simpa using h)
  rwa [List.append_nil,load] at q

theorem record (h : Ready x u d) :
    Pin.Passage.Verdict (fun v => run x v 2) (stateAt u d) (due u.length) := by
  obtain ⟨p,q⟩ := send h
  rw [←q]
  exact Pin.Passage.record p (Pin.ready _)

theorem exterior (h : Ready x u d) (i : Int) (l : i<13) : x i=bit (38+i) := by
  have q := (Pin.ready _).exterior (send h).1 (Nat.zero_le _) i l
  rwa [show (51:Int)+39*↑(0:Nat)+(i-13)=38+i by omega] at q

theorem finite (u : Program) (d : Bool) (i : Int) (l : base u.length+7<i) :
    row u d i=false := by
  simp only [row,install,if_neg (by omega : ¬i-base u.length<0),
    if_neg (by omega : ¬i-base u.length<8)]

end Rule30.Penta.Splice.Bell
