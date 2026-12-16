import Rule30.CompassQueueFlareDriftScanRun

/-! A controlled test acts on one cell 14 or 15 ticks before a contact. It has a fixed physical location once the width and the requested station are given. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Bell.Crest.Scan.Relay (Contact)
open Center (word_bit)
open Center.Reverse (word short)

def arrive (j : Nat) := 33+572*j
def testAt (j : Nat) := 35+572*j
def line (q : Nat) : Int := 10+286*↑q
def field (x : Row) (q : Nat) := slide x (286*↑q)
def mark (x : Row) (q : Nat) := Cut.PulseAt (field x q) 9 false
def flip (x : Row) (q : Nat) := Copy.flip (run x 2) (line q)
def watch (x : Row) (j q t : Nat) :=
  if t<testAt j then run x t else
    run (flip (run x (arrive j)) q) (t-testAt j)
def ring (x : Row) (j q t : Nat) := watch x j q t 2
def sample (m : Nat) (x : Row) (j q s : Nat) := view m (watch x j q (tickAt m s))

variable {x : Row} {m k j q t : Nat}

theorem separation (j : Nat) : testAt j=arrive j+2 := by unfold testAt arrive;omega

theorem single (x : Row) (j q t : Nat) :
    watch x j q t=if t<testAt j then run x t else
      run (Copy.flip (run x (testAt j)) (line q)) (t-testAt j) := by
  rw [watch,flip,←run_add,←separation]

theorem prior (x : Row) (m j q s : Nat) (h : s<j) :
    sample m x j q s=readAt m x s := by
  rw [sample,watch,if_pos (by unfold tickAt testAt;split <;> omega)]
  rfl

theorem coordinates (x : Row) (q : Nat) :
    field (flip x q) q=Cut.cut (field x q) false := by
  rw [field,Cut.cut,field,slideRun]
  funext i
  simp only [flip,slide,Copy.flip,line,Cut.lag,Cut.pin,
    show i+286*↑q=10+286*↑q ↔ i=10 by omega]
  rfl

theorem packet (h : j≤k) : mark (run (yes k) (arrive j)) (k-j) := by
  have a := (Mill.Socket.ready k).opened.send
    (z:=false) (a:=true) (b:=false) (c:=false) rfl
  rw [Mill.Socket.change,if_neg (by decide),←run_add] at a
  have b := a.flight (22*j)
  rw [←run_add,show 15+18+26*(22*j)=arrive j by unfold arrive;omega,
    show Mill.base k-13*↑(22*j:Nat)=9+286*↑(k-j:Nat) by unfold Mill.base;omega,
    decide_eq_false (by omega : (22*j)%2≠1),Bool.false_xor] at b
  rw [mark,field,Cut.PulseAt,slideWord]
  refine ⟨?_,b.2⟩
  intro i l
  rw [slide,yes,b.1 _ (by omega)]
  congr 1;omega

theorem low (h : mark x q) : run x 2 (line q)=false := by
  have a := Cut.read (Cut.contact h) false
  rw [field,slideRun,slide] at a
  exact a

theorem periodic (j : Nat) : run bare (arrive j)=bare := by
  rw [show arrive j=11*(3+52*j) by unfold arrive;omega,Mill.Socket.returns]

theorem clean (q : Nat) : field bare q=bare := by
  funext i
  rw [field,slide,bare,bare]
  exact same (by omega)

theorem waiting : Contact bare true := by
  constructor
  · intro i _
    rw [bare]
    exact same (by omega)
  decide +kernel

theorem high (q : Nat) : run bare 2 (line q)=true := by
  rw [Mill.Socket.orbit,line,same (j:=38+10+39*2) (by omega)]
  decide

theorem comparison (h : j≤k) :
    run (yes k) (testAt j) (line (k-j))=false ∧ run bare (testAt j) (line (k-j))=true := by
  rw [separation,run_add,run_add,periodic]
  exact ⟨low (packet h),high _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch
