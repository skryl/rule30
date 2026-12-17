import Rule30.TrackCanvasSource
import Rule30.TrackCanvasStation

/-!
Two fixed alternating maps implement one generation each. The physical
input is two raw cells. The source interpreter below inspects the four
data cells only to state the simulation theorem. Neither alarm uses it.
-/
namespace Rule30.TrackCanvas
open DoubleRelay.Bobbin
open HiddenTile.Holly.Home.Sixteen (Nibble)
open TagRelay.Apex
open TagRelay.Apex.Beacon
open TagRelay.Sixteen.Switch (Table)
open Station
set_option Elab.async false

def tables (p : Bool) (n : Nat) : Table := if n%2=0 then writeX else writeY p
def install (p a b : Bool) := board (tables p) (initial a b)
def startAt (p a b : Bool) := CTS.initial (source p) (Weave.input (seed a b))
def read (x : Row) := Bank.label (x (-518)) (x (-458)) (x (-361)) (x (-365))
def queue (p : Bool) (n : Nat) (i : Nibble) :=
  if n%2=0 then xQueue p (Bank.value i) else yQueue p (yValue i)
def sample (p : Bool) (x : Row) (n : Nat) :=
  queue p n (Bank.phase (read (run x (visit n+663))))

theorem repeats (p : Bool) : Echo.Repeats (Long.program (tables p)) 2 := by
  intro n
  simp only [Long.program,tables,show (2+n)%2=n%2 by omega]

theorem encoding (p : Bool) :
    ∃e : Encoding,∀a b : Bool,e.row [a,b]=install p a b := by
  obtain ⟨e,d⟩ := periodic (repeats p) (by decide)
  refine ⟨{e with data := fun w => e.data (w++[false,false]),
                  start := fun w => e.start (w++[false,false])},?_⟩
  intro a b
  have s : Bank.Socket.bits (initial a b)=[a,b,false,false] := by
    cases a <;> cases b <;> rfl
  have z := d (initial a b)
  rw [s] at z
  exact z

theorem literal (p a b : Bool) :
    install p a b 1954=a ∧ install p a b 1955=b := by
  have h := Bank.Socket.pins (stock (tables p)) (fun _ => false) (initial a b)
  exact ⟨h.1.trans (Bank.independent a b false false).1,
    h.2.1.trans (Bank.independent a b false false).2.1⟩

theorem difference (p a b c d : Bool) (j : Int) :
    install p a b j≠install p c d j ↔ (j=1954 ∧ a≠c) ∨ (j=1955 ∧ b≠d) := by
  by_cases w : j=1954
  · subst j
    simp [(literal p a b).1,(literal p c d).1]
  by_cases z : j=1955
  · subst j
    simp [(literal p a b).2,(literal p c d).2]
  have h := Bank.Socket.pins (stock (tables p)) (fun _ => false) (initial a b)
  have g := Bank.Socket.pins (stock (tables p)) (fun _ => false) (initial c d)
  have e : install p a b j=install p c d j := by
    by_cases i : j=1958
    · subst j
      exact (h.2.2.1.trans (Bank.independent a b false false).2.2.1).trans
        (g.2.2.1.trans (Bank.independent c d false false).2.2.1).symm
    by_cases k : j=1961
    · subst j
      exact (h.2.2.2.trans (Bank.independent a b false false).2.2.2).trans
        (g.2.2.2.trans (Bank.independent c d false false).2.2.2).symm
    exact Bank.Socket.unchanged (stock (tables p)) (fun _ => false) (initial a b) (initial c d) j w z i k
  simp [w,z,e]

theorem update (p : Bool) (n : Nat) (i : Nibble) :
    queue p (n+1) (tables p n i)=Code.pass (queue p n i) := by
  by_cases h : n%2=0
  · rw [queue,queue,tables,if_pos h,if_neg (by omega),if_pos h,writeX,(inverse _).2,consumeX]
  rw [queue,queue,tables,if_neg h,if_pos (by omega),if_neg h,writeY,
    (Bank.inverse _).1,consumeY]

theorem empty (p : Bool) (n : Nat) (i : Nibble) : (queue p n i).tape=[] ↔ i=5 := by
  rw [queue]
  split
  · rw [xEmpty,(Bank.inverse _).2]
  rw [yEmpty,(inverse _).1]

theorem epoch (p a b : Bool) (n : Nat) :
    queue p n (Long.state (tables p) (Bank.phase (initial a b)) n)=Code.epoch (startAt p a b) n := by
  induction n with
  | zero =>
    rw [Long.state,queue,if_pos rfl,(Bank.inverse _).1,Code.epoch]
    exact start _ _ _
  | succ n ih => rw [Long.state,update,ih,Code.epoch]

theorem measured {f : Nat → Table} {x : Row} {i : Nibble}
    (h : started f i x) (n : Nat) :
    Bank.phase (read (run x (visit n+663)))=Long.state f i n := by
  obtain ⟨a,b,c,d,_⟩ := cells h n
  rw [read,a,b,c,d]
  have q : ∀v : Nibble,Bank.label (Bank.a v) (Bank.b v) (Bank.c v) (Bank.d v)=v := by
    decide +kernel
  rw [q,(Bank.inverse _).2]

theorem runs (p a b : Bool) (n : Nat) :
    sample p (install p a b) n=iterateSource CTS.next (startAt p a b) (Code.elapsed (startAt p a b) n) := by
  rw [sample,install,measured (enters _ _),epoch,Code.source]

theorem causal (p a b : Bool) (n : Nat) :
    let q := sample p (install p a b) n
    sample p (install p a b) (n+1)=iterateSource CTS.next q q.tape.length := by
  dsimp only
  rw [runs,runs,Code.source,Code.source,Code.cycle,Code.epoch]

theorem alarm (p a b : Bool) (t : Nat) :
    Stamp.detector.fires (run (install p a b) t) ↔
      ∃n,t=visit n ∧ (Code.epoch (startAt p a b) n).tape=[] := by
  rw [install,spatial (enters _ _)]
  exact exists_congr fun n => and_congr_right' (by rw [←epoch,empty])

theorem sparse (p a b dense : Bool) (t : Nat) :
    Long.test Long.count dense (install p a b) t ↔
      ∃n,t=visit n+2109 ∧ (Code.epoch (startAt p a b) n).tape=[] := by
  rw [install,column (enters _ _)]
  exact exists_congr fun n => and_congr_right' (by rw [←epoch,empty])

theorem detects (p a b : Bool) :
    Stamp.detector.eventually (install p a b) ↔ Halts CTS.next CTS.halted (startAt p a b) := by
  rw [Code.boundary]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,_,q⟩ := (alarm p a b t).mp h
    exact ⟨n,q⟩
  rintro ⟨n,q⟩
  exact ⟨visit n,(alarm p a b _).mpr ⟨n,rfl,q⟩⟩

end Rule30.TrackCanvas
