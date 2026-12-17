import Rule30.TrackAcreWide
import Rule30.TrackAcreResult

/-! Simultaneous snapshots. Every X position is read on row 40.
Every Y position is read on row 44. Empty optional positions have
eight or twelve physical zeroes. Each bank uses distinct sites. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open TrackRibbon (Group useful burst program)
open DoubleRelay.Bobbin
open Packet (Has evolve)
open TrackBrake (trim)
set_option Elab.async false
set_option maxHeartbeats 1600000

def lane (m i : Nat) := lead m i+37
def rail (p : Bool) : Nat := if p then 1 else 0
def Xfirst (p : Bool) := [3,rail p,4,11,12,15,20,21]
def Xmore : List Nat := [22,2,25,26,28,37,38,39]
def Yfirst : List Nat := [4,9,2,0,13,17,23,27,29,32,34,37]
def Ymore : List Nat := [39,40,43,3,47,52,53,54,55,58,64,67]

theorem unique_cells (p : Bool) : (Xfirst p++Xmore).Nodup ∧ (Yfirst++Ymore).Nodup ∧
    (Xfirst p++Xmore).length=16 ∧ (Yfirst++Ymore).length=24 ∧
    (Xfirst p++Xmore).all (fun j => decide (j<40))=true ∧
    (Yfirst++Ymore).all (fun j => decide (j<68))=true := by decide +revert +kernel

abbrev Plates := Word × Word × Word × Word
def sectionAt (x y : Row) (m i : Nat) : Plates :=
  let xbit := fun j : Nat => x (lane m i+j)
  let ybit := fun j : Nat => y (lane m i+4+j)
  ((Xfirst (decide (i=0))).map xbit,Xmore.map xbit,Yfirst.map ybit,Ymore.map ybit)

def shown (a : Bool) : Plates :=
  (Weave.letter a,if a then Weave.letter true else zero 8,
   TrackKiln.Y a,if a then TrackKiln.Y true else zero 12)

def writing (x : Row) (m i : Nat) := sectionAt (run x 40) (run x 44) m i

theorem window_bits (u v : Word) (a : Bool) (d : Nat) (l : d≤45) :
    let x := code.row (u++a::v)
    let m := u.length+1+v.length
    let i := u.length
    Has (run x d) (lead m i-3+d) 131
      (evolve (panelBits (decide (i=0)) a) (1+d)) := by
  have h := panel_all (basis u) (basis v) (datum a) false
  simp only [basis,List.length_append,List.length_cons,List.length_map,
    show u.length+(v.length+1)=u.length+1+v.length by omega] at h
  have f := h.after (m:=131) (1+d) (by omega)
  rw [←run_add,←Nat.add_assoc,show 274+1=275 by decide,
    show ∀z : Int,z-3+↑(1+d:Nat)=z+1-3+↑d by intro;omega] at f
  dsimp only
  rw [field,lead]
  simp only [basis,List.map_append,List.map_cons]
  exact f

private def measure_bits (p a : Bool) : Plates :=
  let xbit := (evolve (panelBits p a) 41).testBit
  let ybit := (evolve (panelBits p a) 45).testBit
  ((Xfirst p).map xbit,Xmore.map xbit,Yfirst.map ybit,Ymore.map ybit)

private theorem exact_bits (p a : Bool) : measure_bits p a=shown a := by decide +revert +kernel

theorem writes (u v : Word) (a : Bool) :
    writing (code.row (u++a::v)) (u.length+1+v.length) u.length=shown a := by
  let x := code.row (u++a::v)
  let m := u.length+1+v.length
  let i := u.length
  let p := decide (i=0)
  have h := window_bits u v a 40 (by decide)
  have g := window_bits u v a 44 (by decide)
  dsimp only at h g
  rw [show ∀z : Int,z-3+↑(40:Nat)=z+37 by intro;omega] at h
  rw [show ∀z : Int,z-3+↑(44:Nat)=z+37+4 by intro;omega] at g
  have before (w : List Nat) (e : w.all (fun j => decide (j<131))=true) :
      w.map (fun j : Nat => run x 40 (lane m i+j))=w.map (evolve (panelBits p a) 41).testBit := by
    exact List.map_congr_left fun j k => (h j (of_decide_eq_true (List.all_eq_true.mp e j k))).symm
  have after (w : List Nat) (e : w.all (fun j => decide (j<131))=true) :
      w.map (fun j : Nat => run x 44 (lane m i+4+j))=w.map (evolve (panelBits p a) 45).testBit := by
    exact List.map_congr_left fun j k => (g j (of_decide_eq_true (List.all_eq_true.mp e j k))).symm
  change sectionAt (run x 40) (run x 44) m i=_
  dsimp only [sectionAt]
  rw [before _ (by cases i <;> simp [Xfirst,rail]),before Xmore (by decide),
    after Yfirst (by decide),after Ymore (by decide)]
  exact exact_bits p a

def unpack (v : Plates) :=
  (trim v.1 ++ trim v.2.1,trim v.2.2.1 ++ trim v.2.2.2)
def snapshot (x y : Row) (m : Nat) : Nat → Nat → Word × Word
  | _,0 => ([],[])
  | i,k+1 =>
    let a := unpack (sectionAt x y m i)
    let b := snapshot x y m (i+1) k
    (a.1++b.1,a.2++b.2)

theorem decoded (a : Bool) : unpack (shown a)=
    (Weave.input (Track.emit program a),TrackKiln.ledger (Track.emit program a)) :=
  by cases a <;> rfl

theorem whole (w u v : Word) (l : w=u++v) :
    let x := code.row w
    snapshot (run x 40) (run x 44) w.length u.length v.length=
      (Weave.input (burst (basis v)),TrackKiln.ledger (burst (basis v))) := by
  induction v generalizing u with
  | nil => rfl
  | cons a v ih =>
    have h := ih (u++[a]) (by simp [l])
    rw [List.length_append,List.length_singleton] at h
    subst w
    have q := writes u v a
    rw [show u.length+1+v.length=(u++a::v).length by simp;omega,writing] at q
    dsimp only at h ⊢
    rw [List.length_cons,snapshot,q,decoded,h]
    simp only [burst,basis,List.map_cons,List.flatMap_cons,Weave.input,TrackKiln.ledger,
      List.flatMap_append]
    rfl

theorem simultaneous (w : Word) :
    let x := code.row w
    let s := TrackRibbon.source (TrackRibbon.input (basis w) false)
    snapshot (run x 40) (run x 44) w.length 0 w.length=
      ((Code.epoch s 4).tape,(Code.epoch s 5).tape) := by
  dsimp only
  refine (whole w [] w rfl).trans ?_
  have e := congrArg (fun t => (t.1,t.2.1)) (TrackRibbon.actual (basis w) false)
  exact e.symm

end Rule30.TrackAcre
