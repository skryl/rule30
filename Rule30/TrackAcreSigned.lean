import Rule30.TrackAcreEncoding

/-! The signed installation has no preliminary execution. From the
raw input at tick 0, use ticks 1–4 for X, 5–8 for Y, and the later
command windows for the next X. The three tapes refer to ordinary
epochs 4, 5 and 6 of the stated eight-phase source. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Seven.Edge.Sound.RelayGate
open TrackRibbon (Group useful)
set_option Elab.async false

def clock (i : Nat) := issue i-275
def look (x : Row) (n i : Nat) (p : Point) :=
  run x (p.1-1) (site n i+p.1+p.2)
def channel (x : Row) (n i : Nat) : TrackRibbon.Triple :=
  (banks (look x n i) |>.1,banks (look x n i) |>.2,TrackBrake.trim
    (TrackRibbon.last.map (TrackRibbon.probe (TrackRibbon.frameAt x 275 n (index i)))))
def trace (x : Row) (n : Nat) : Nat → Nat → TrackRibbon.Triple
  | _,0 => ([],[],[])
  | i,m+1 => TrackRibbon.add (channel x n i) (trace x n (i+1) m)

theorem reading (x : Row) (n i : Nat) :
    channel (run x 275) n i=group x n i := by
  have e (l : List Point) (h : l.all (fun p => decide (1≤p.1))=true) :
      l.map (look (run x 275) n i)=l.map (read x n i) := by
    apply List.map_congr_left
    intro p g
    have a : 1≤p.1 := of_decide_eq_true (List.all_eq_true.mp h p g)
    rw [look,read,←run_add,show 275+(p.1-1)=274+p.1 by omega]
  have f : TrackRibbon.frameAt (run x 275) 275 n (index i)=TrackRibbon.focus x n (index i) := by
    have l : 275≤Fold.letter (index i) := Nat.le_trans (by decide) (time i).2
    funext k
    rw [TrackRibbon.frameAt,TrackRibbon.focus,←run_add,Nat.add_sub_of_le l]
  rw [channel,f,banks,e firstX (by decide),e extraX (by decide),e firstY (by decide),
    e extraY (by decide)]
  rfl

theorem agreeing (x : Row) (n i k : Nat) : trace (run x 275) n i k=gather x n i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [trace,gather,reading,ih]

theorem measured (w : Word) :
    trace (code.row w) (count w.length) 0 w.length=
      TrackRibbon.sourceTapes (TrackRibbon.input (basis w) false) := by
  rw [layout,wired,active,agreeing]
  have r := all (basis w) false
  simpa only [basis,List.length_map] using r

theorem ordered (i : Nat) : 194≤clock i ∧ clock i+6<clock (i+1) := by
  have l := time i
  have p := time (i+1)
  have m := monotone (show i<i+1 by omega)
  unfold clock
  omega

theorem memory (u v : Word) (a : Bool) :
    let x := code.row (u++a::v)
    let m := u.length+1+v.length
    let i := u.length
    let z := lead m i
    let k := port (count m) i
    (x z,run x 4 (z+4),run x 8 (z+8),
      run x (clock i) k,run x (clock i+2) (k+2))=(a,a,a,a,a) := by
  have h := arrives (basis u) (basis v) (datum a) false
  simp only [basis,List.length_map,List.length_append,List.length_cons,
    show u.length+(v.length+1)=u.length+1+v.length by omega] at h
  dsimp only
  have p := (time u.length).2
  rw [input,field,field,field,field,clock,Nat.add_sub_of_le (by omega),
    ←Nat.add_assoc,Nat.add_sub_of_le (by omega),lead,
    show ∀z : Int,z+1+4=z+5 by intro;omega,
    show ∀z : Int,z+1+8=z+9 by intro;omega]
  simp only [basis,List.map_append,List.map_cons]
  have t := congrArg Prod.snd h
  exact congrArg (Prod.mk a) t

theorem interrupted (u v : Word) (a : Bool) :
    let x := code.row (u++a::v)
    let m := u.length+1+v.length
    let i := u.length
    let z := lead m i
    let k := port (count m) i
    let y := Recurrent.toggle (run x 8) (z+8)
    run y (clock i-8) k=(!a) ∧ run y (clock i+2-8) (k+2)=(!a) ∧
      ∀j>k,run y (clock i-8) j=run x (clock i) j := by
  have h := control (basis u) (basis v) (datum a) false 9 (by decide)
  simp only [basis,List.length_map,List.length_append,List.length_cons,
    show u.length+(v.length+1)=u.length+1+v.length by omega] at h
  dsimp only
  have p := (time u.length).2
  rw [field,field,clock,Nat.add_sub_of_le (by omega),
    show issue u.length-275-8=issue u.length-(274+9) by omega,
    show issue u.length-275+2-8=issue u.length+2-(274+9) by omega,lead,
    show ∀z : Int,z+1+8=z+9 by intro;omega]
  simp only [basis,List.map_append,List.map_cons]
  exact h

end Rule30.TrackAcre
