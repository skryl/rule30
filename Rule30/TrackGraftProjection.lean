import Rule30.TrackGraftTail

/-! The mounted row uses the same records at all times as the
finite test array. Translation is a constant of the layout. In
particular no readout starts or edits a new orbit. -/
namespace Rule30.TrackGraft
open HiddenTile.Ivy.Fifo (Word)
open TrackBrake (clock fuse)
set_option Elab.async false

def paired : Word → Data
  | a::b::w => (a,b)::paired w
  | _ => []

def layout (u : Word) := ((paired u).length.log2,paired u)
def install := pack layout

theorem unpacked (w : Data) : paired (unpack w)=w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [show unpack (p::w)=p.1::p.2::unpack w from rfl,paired,ih]

variable {d i k t : Nat} {w : Data} {y : Bool}

theorem material (g : Group d) : install.row (unpack g.pairs)=mount d g.pairs := by
  rw [install,literal,layout,unpacked,g.count,Nat.log2_two_pow]

theorem read_raw (x : Row) (d t : Nat) (j : Int) :
    run (relative x d) t j=run x t (j-↑(endTime d)-16) := by
  induction t generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

theorem preserved (l : t≤endTime d) (z : Int) (u : ↑(2*endTime d)≤z) :
    run (relative (mount d w) d) t (z-↑t)=run (load (d+1) w) t (z-↑t) := by
  have q := TrackBrake.cone (a:=0) (j:=z) (t:=t) (x:=relative (mount d w) d)
    (y:=load (d+1) w) (by intro j a b;rw [Int.zero_add,intact _ _ _ (by omega)])
  rwa [Int.zero_add] at q

theorem board_preserved (w : Data) (l : t≤endTime d) (i : Nat) (y : Bool) :
    board (relative (mount d w) d) (d+1) t i y=board (load (d+1) w) (d+1) t i y := by
  have h : sample (relative (mount d w) d) (d+1) t i=sample (load (d+1) w) (d+1) t i := by
    funext p
    apply preserved l
    unfold place endTime;omega
  simp only [board,read,h]

theorem mounted (w : Data) (l : t≤endTime d) (i : Nat) (y : Bool) :
    snapshot (relative (mount d w) d) (d+1) t i y=snapshot (load (d+1) w) (d+1) t i y := by
  simp only [snapshot,board_preserved w l]

theorem collection (l : tickAt k y≤TrackBrake.stop d) (u : i≤w.length) :
    snapshot (load d w) d (tickAt k y) i y=(prior d k w i).flatMap (code y) := by
  unfold snapshot prior
  rw [←flat]
  induction i with
  | zero => rfl
  | succ i ih =>
    have a := List.getElem?_eq_getElem (show i<w.length by omega)
    rw [fuse,fuse,ih (by omega),component a l]
    simp only [symbol,a,Option.getD_some]

end Rule30.TrackGraft
