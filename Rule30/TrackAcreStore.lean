import Rule30.TrackAcreSurface

/-! All input letters are present at tick 275. The two X positions
for every letter are recorded in ticks 276–279. The two Y positions
are recorded in ticks 280–283. No command is read before tick 469. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Seven.Edge.Sound.RelayGate
open TrackRibbon (Group useful program)
open DoubleRelay.Bobbin
open Packet (Has evolve)
open TrackBrake (trim)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1024

abbrev Point := Nat × Nat

def firstX : List Point := [(2,0),(3,0),(2,3),(2,10),(2,13),(2,14),(2,15),(2,17)]
def extraX : List Point := [(2,24),(5,0),(2,26),(2,27),(3,2),(3,5),(3,9),(3,13)]
def firstY : List Point := [(6,10),(6,16),(6,0),(7,0),(6,20),(6,21),
  (6,26),(6,27),(6,32),(7,2),(7,6),(7,7)]
def extraY : List Point := [(7,8),(7,9),(7,12),(9,0),(7,13),(7,14),
  (7,15),(7,17),(7,18),(7,22),(7,30),(7,31)]
def pins := firstX++extraX++firstY++extraY

theorem unique : pins.length=40 ∧ pins.Nodup ∧
    (firstX++extraX).all (fun p => decide (2≤p.1 ∧ p.1≤5))=true ∧
    (firstY++extraY).all (fun p => decide (6≤p.1 ∧ p.1≤9))=true ∧
    pins.all (fun p => decide (p.1=9 → p.2=0))=true := by decide +kernel

def banks (f : Point → Bool) :=
  (trim (firstX.map f) ++ trim (extraX.map f),trim (firstY.map f) ++ trim (extraY.map f))

def read (x : Row) (n i : Nat) (v : Point) :=
  run x (274+v.1) (site n i+v.1+v.2)
def issued (x : Row) (n i : Nat) := banks (read x n i)

private def probe (k : Nat) (v : Point) := (evolve k v.1).testBit v.2
private theorem shown (x : Row) (n i k : Nat) (h : Has (run x 274) (site n i) 55 k)
    (v : Point) (r : v.2+2*v.1<55) : read x n i v=probe k v := by
  rw [read,probe,run_add,h.after (m:=v.2+1) v.1 (by omega) v.2 (by omega)]

private theorem compared (x : Row) (n i k : Nat) (h : Has (run x 274) (site n i) 55 k) :
    issued x n i=banks (probe k) := by
  have q (l : List Point) (e : l.all (fun v => decide (v.2+2*v.1<55))=true) :
      l.map (read x n i)=l.map (probe k) := by
    apply List.map_congr_left
    intro v m
    exact shown _ _ _ _ h v (of_decide_eq_true (List.all_eq_true.mp e v m))
  rw [issued,banks,banks,q firstX (by decide),q extraX (by decide),
    q firstY (by decide),q extraY (by decide)]

private theorem expected (p a : Bool) : banks (probe (mask p a))=
    (Weave.input (Track.emit program a),TrackKiln.ledger (Track.emit program a)) :=
  by decide +revert +kernel

theorem records (u v : List Group) (g : Group) (b : Bool) :
    let gs := u++g::v
    let e := Track.emit program (useful g)
    issued (install gs b) (count gs.length) u.length=(Weave.input e,TrackKiln.ledger e) :=
  (compared _ _ _ _ (panel u v g b)).trans (expected _ _)

theorem copies (u v : List Group) (g : Group) (b : Bool) :
    let gs := u++g::v
    let f := read (install gs b) (count gs.length) u.length
    let a := useful g
    (f (1,0),f (2,0),f (3,0),f (5,0),f (6,0),f (7,0),f (9,0))=(a,!a,a,a,!a,a,a) := by
  have z (p a : Bool) :
      let f := probe (mask p a)
      (f (1,0),f (2,0),f (3,0),f (5,0),f (6,0),f (7,0),f (9,0))=(a,!a,a,a,!a,a,a) :=
    by decide +revert +kernel
  have q := shown _ _ _ _ (panel u v g b)
  dsimp only
  rw [q (1,0) (by decide),q (2,0) (by decide),q (3,0) (by decide),
    q (5,0) (by decide),q (6,0) (by decide),q (7,0) (by decide),q (9,0) (by decide)]
  exact z _ _

def sensor (n i : Nat) := site n i+9

/-- Use the current row only for the age-nine measurement. -/
def middle (x r : Row) (n i : Nat) :=
  let f := fun v : Point => if v.1=9 then r (sensor n i) else read x n i v
  trim (firstY.map f) ++ trim (extraY.map f)

private def blanked (k : Nat) (v : Point) :=
  if v.1=9 then false else probe k v

theorem shortened (u v : List Group) (g : Group) (b : Bool) (d : useful g=true) (r : Row)
    (m : r (sensor (count (u++g::v).length) u.length)=false) :
    middle (install (u++g::v) b) r (count (u++g::v).length) u.length=TrackKiln.Y true := by
  let n := count (u++g::v).length
  let x := install (u++g::v) b
  let f := fun v : Point => if v.1=9 then r (sensor n u.length) else read x n u.length v
  let k := mask (decide (u.length=0)) true
  have a := panel u v g b
  dsimp only at a
  rw [d] at a
  have q (l : List Point) (e : l.all (fun v => decide (v.2+2*v.1<55))=true) :
      l.map f=l.map (blanked k) := by
    apply List.map_congr_left
    intro z h
    have t := shown _ _ _ _ a z (of_decide_eq_true (List.all_eq_true.mp e z h))
    change read x n u.length z=probe k z at t
    change r (sensor n u.length)=false at m
    unfold f blanked
    rw [m,t]
  change trim (firstY.map f) ++ trim (extraY.map f)=_
  rw [q firstY (by decide),q extraY (by decide)]
  exact (show ∀p : Bool,trim (firstY.map (blanked (mask p true))) ++
    trim (extraY.map (blanked (mask p true)))=TrackKiln.Y true by decide +kernel) _

theorem identical (x r : Row) (n j : Nat) (h : r (sensor n j)=run x 283 (sensor n j)) :
    middle x r n j=(issued x n j).2 := by
  have e (l : List Point) (a : l.all (fun v => decide (v.1=9 → v.2=0))=true) :
      l.map (fun v => if v.1=9 then r (sensor n j) else read x n j v)=l.map (read x n j) := by
    apply List.map_congr_left
    intro z d
    have w : z.1=9 → z.2=0 := of_decide_eq_true (List.all_eq_true.mp a z d)
    by_cases b : z.1=9
    · rw [if_pos b,h,read,b,w b,Int.natCast_zero,Int.add_zero];rfl
    rw [if_neg b]
  dsimp only [middle]
  rw [e firstY (by decide),e extraY (by decide)]
  rfl

end Rule30.TrackAcre
