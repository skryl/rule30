import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareCells

/-! Positions and polarities of the marks have no effect on
the horizon. Their clock correction also ignores the data. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis
open Four (relay source table)
set_option Elab.async false


theorem cellWidth (c : Cell) :
    Axis.width (block c)=if c.mark.isSome then 112 else 56 := by
  rcases c with ⟨x,_|v⟩
  · cases x <;> rfl
  cases x <;> cases v <;> rfl

theorem extra (c : Cell) (j : Nat) (u : List Cell) :
    Axis.width (strip (place c j u))=Axis.width (block c)+Axis.width (strip u) := by
  induction j generalizing u with
  | zero => rw [place,strip,List.flatMap_cons,←strip,Axis.add]
  | succ j ih =>
    cases u with
    | nil => rw [place,strip,List.flatMap_cons,←strip,Axis.add]
    | cons d u =>
      rw [place,strip,strip,List.flatMap_cons,List.flatMap_cons,←strip,←strip,Axis.add,Axis.add,ih]
      omega

theorem work (g : Gate) (w : Word) (x y : Bool) :
    Axis.width (data g w x y)=56*(w.length+3) + 56 := by
  have l : Axis.width (strip (plain w))=56*w.length := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      change Axis.width (block ⟨b,none⟩ ++ strip (plain w))=_
      rw [Axis.add,cellWidth,ih,List.length_cons]
      change 56+_=_
      omega
  rw [data,cells,extra,extra,cellWidth,cellWidth,l]
  change 112+(112+_)=_
  omega

def span (n : Nat) := 336+112*n

theorem rank (g : Gate) (w : Word) (x y : Bool) :
    Station.horizon source (packet g w x y) 1=span w.length := by
  let v := packet g w x y
  have l : arrival source v 1=v.length :=
    (boundary source v 0).2.trans (Nat.zero_add _)
  have e : (line source v (arrival source v 1)).length=56*(w.length+3)+56 := by
    rw [line,reached,Code.epoch]
    change (Code.pass (Weave.start table (false,data g w x y))).tape.length=_
    rw [Weave.first]
    exact work _ _ _ _
  change arrival source v (1+1)=_
  rw [(boundary source v 1).2,e,l,show v=Weave.input (data g w x y) from rfl,Weave.length,size,span]
  omega

theorem generated (g : Gate) (w : Word) (x y : Bool) :
    line source (packet g w x y) (span w.length)=Weave.input (copies (weight g x y)) := by
  rw [←rank g w x y]
  exact (at_round table (data g w x y) 1).trans
    (congrArg (fun s => Weave.input s.2) (steady g w x y 0))

def fee : Option Bool → Nat
  | none => 0
  | some false => 2*(256^2+256^3)
  | some true => 2*(256^3+256^4)

def bias : List (Option Bool) → Nat
  | [] => 0
  | z::u => fee z+2^56*bias u

def layout (n : Nat) (g : Gate) := (cells g (List.replicate n false) false false).map Cell.mark
def surcharge (n : Nat) (g : Gate) := bias (layout n g)

private theorem same {c e : Cell} (h : c.mark=e.mark) (j : Nat) {u v : List Cell}
    (t : u.map Cell.mark=v.map Cell.mark) :
    (place c j u).map Cell.mark=(place e j v).map Cell.mark := by
  induction j generalizing u v with
  | zero => simp [place,h,t]
  | succ j ih =>
    cases u with
    | nil => cases v <;> simp [place,h] at t ⊢
    | cons x u =>
      cases v with
      | nil => simp at t
      | cons y v =>
        rw [List.map_cons,List.map_cons,List.cons.injEq] at t
        rw [place,place,List.map_cons,List.map_cons,t.1,ih t.2]

theorem fixed (g : Gate) (w : Word) (x y : Bool) :
    (cells g w x y).map Cell.mark=layout w.length g := by
  unfold layout cells
  apply same
  · rfl
  apply same
  · rfl
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (none::·) ih

theorem raise (c : Cell) {u v : Word} {r : Nat} (h : Axis.initial u=Axis.initial v+r) :
    Axis.initial (block c ++ u)=Axis.initial (block ⟨c.bit,none⟩ ++ v)+(fee c.mark+2^56*r) := by
  simp [Axis.initial,age] at h
  rcases c with ⟨x,_|b⟩
  · cases x <;> simp [Axis.initial,age,block,head_byte,fee] <;> omega
  cases x <;> cases b <;> simp [Axis.initial,age,block,head_byte,fee] <;> omega

theorem displaced (g : Gate) (w : Word) (x y : Bool) :
    age 0 (packet g w x y)=Axis.initial (neutral (vector g.j g.k w x y))+surcharge w.length g := by
  rw [surcharge,←fixed g w x y,←literal g w x y]
  change Axis.initial (strip (cells g w x y))=_
  generalize cells g w x y=u
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [List.map_cons,List.map_cons,bias]
    exact raise c ih

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
