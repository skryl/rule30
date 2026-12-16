import Rule30.CompassBellApertureSevenSoundPortRivetFreeStage

/-! A local four-cell gate marks each thirteenth tick. The three
leftmost cells also distinguish the second gate of each cycle. The
output cell at zero is independent of both marker definitions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free

def mark (a b c d : Bool) := !b && !c && !(a && d)
def narrow (a b c : Bool) := !a && !b && !c

def gate (x : Row) := mark (x (-4)) (x (-3)) (x (-2)) (x (-1))
def strike (x : Row) := narrow (x (-4)) (x (-3)) (x (-2))

def beat (x : Row) := gate x && x 0
def alarm (x : Row) := !x (-3) && !x (-2) && !x 0

def Frame (x : Row) (t : Nat) :=
  gate x=decide (t%13=12) ∧ strike x=decide (t%26=25)

def Healthy (x : Row) (t : Nat) := Frame x t ∧ (x (-3)=false → x (-2)=false → x 0=true)

theorem Healthy.signal (h : Healthy x t) :
    beat x=decide (t%13=12) ∧ alarm x=false := by
  simp only [beat,alarm,←h.1.1,gate,mark]
  have m := h.2
  cases a : x (-3) <;> cases b : x (-2) <;> simp [a,b] at m ⊢
  simp [m]


def cell (t i : Nat) := (Loop.track i).1.testBit (t%26)

theorem marker : ∀ t : Fin 20,
    mark (cell t.val 4) (cell t.val 3) (cell t.val 2) (cell t.val 1)=decide (t.val%13=12) ∧
    narrow (cell t.val 4) (cell t.val 3) (cell t.val 2)=decide (t.val%26=25) ∧
    (cell t.val 3=false → cell t.val 2=false → cell t.val 0=true) := by decide +kernel

variable {x : Row} {t : Nat}

theorem known (h : Aligned x (wave Loop.high) t) (i : Nat) :
    x (-↑i)=cell t i := by
  rw [h,Loop.phase]
  rfl

theorem early (h : Entry x) (l : t<20) : Healthy (run x t) t := by
  have r := known (arriving h (Nat.le_of_lt l)).1
  let y := run x t
  have a : y (-4)=cell t 4 := r 4
  have b : y (-3)=cell t 3 := r 3
  have c : y (-2)=cell t 2 := r 2
  have d : y (-1)=cell t 1 := r 1
  have e : y 0=cell t 0 := r 0
  obtain ⟨u,v,k⟩ := marker ⟨t,l⟩
  change Healthy y t
  simp only [Healthy,Frame,gate,strike,a,b,c,d,e]
  exact ⟨⟨u,v⟩,k⟩

theorem slab (h : Aligned x (wave Loop.high) 20) : Has x (-9) 10 471 := by
  have a : ∀i : Fin 10, (471:Nat).testBit i.val=cell 20 (9-i.val) := by decide +kernel
  intro i l
  rw [show (-9:Int)+↑i= -↑(9-i:Nat) by omega,known h]
  exact a ⟨i,l⟩

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
