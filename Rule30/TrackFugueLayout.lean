import Rule30.TrackFugueCode

/-! A fixed wiring permutation of every eight consecutive literal
letters. The incomplete final group is left in order. There is no
lookup by the current letter values or by the future tape. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open Packet (Has)
open Plan.Packed (join)
set_option Elab.async false

def layout : Word → Word
  | a::b::c::d::e::f::g::h::v => a::e::g::c::b::f::d::h::layout v
  | v => v

def wired (a : Bool) : Word := [a,!a,!a,a,!a,a,true,false]
def arrange (w : Word) := w.flatMap wired
def install : Encoding := {code with data := fun z => code.data (layout z)}

theorem unroll (v : Word) : install.row v=code.row (layout v) := rfl

theorem layout_size (v : Word) : (layout v).length=v.length := by
  induction v using layout.induct with
  | case1 a b c d e f g h v ih => simp only [layout,List.length_cons,ih]
  | case2 v h => rw [layout] <;> exact h

theorem space (z : Word) : (install.data z).length=230*z.length := by
  rw [show install.data z=code.data (layout z) from rfl,length,layout_size]

theorem shift (u v : Word) : layout (letters u++v)=arrange u++layout v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change a :: (!a) :: (!a) :: a :: (!a) :: a :: true :: false :: layout (letters u++v)=_
    rw [ih]
    rfl

theorem ready (u : Word) : install.row (letters u)=code.row (arrange u) := by
  rw [unroll,←List.append_nil (letters u),shift,show layout []=[] from rfl,List.append_nil]

theorem span (w : Word) : (arrange w).length=8*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show arrange (a::w)=wired a++arrange w from rfl,List.length_append,
      show (wired a).length=8 from rfl,ih,List.length_cons]
    omega

def socket (i : Nat) := [0,4,3,6,1,5,2,7][i]?.getD 0
def x0 (i : Nat) := if i=0 then 375 else if i=3 then 38 else if i=7 then 53 else 121
def x1 (i : Nat) := if i=3 then 210 else if i=7 then 21 else 159
def y0 (i : Nat) := if i=0 then 374 else if i%4=3 then 21 else 121
def y1 (i : Nat) := if i%4=3 then 57 else 158
def y2 (i : Nat) := if i%4=3 then 30 else 159
def y3 (i : Nat) := if i%4=3 then 190 else 157

def pin (i q : Nat) := 230*socket i+q
def Xsites (i : Nat) := [x0 i,x1 i,70,71,72,80,144,157].map (pin i)
def Ysites (i : Nat) :=
  [60,70,y0 i,y1 i,74,77,80,84,87,90,y2 i,94,98,101,104,108,
    112,115,118,y3 i,122,126,129,132,136,139,142,146].map (pin i)
def bank (n : Nat) := List.range n
def tape (F : Nat → List Nat) := (bank 8).flatMap F
def both (a b : Option Bool) (t : Nat) := join 1 230 (signal a t) (signal b t)
def strip (v : Word) (t : Nat) : Nat :=
  v.foldr (fun b r => join 1 230 (bits b t) r) 0
def frame (a : Bool) := strip (wired a)
def base (n t : Nat) := 1840*(↑n:Int)+↑t

theorem literal_tile (u v : Word) (a b c d e f g h : Bool) (i : Fin 8) :
    install.row (letters u++[a,b,c,d,e,f,g,h]++v) (base u.length 0+↑(pin i 159))=
      [a,b,c,d,e,f,g,h][i.val] := by
  rw [unroll,List.append_assoc,shift]
  have r (l w : Word) (z : Bool) :
      code.row (arrange u++(l++z::w)) (base u.length 0+↑(230*l.length+159:Nat))=z := by
    rw [←List.append_assoc,show base u.length 0+↑(230*l.length+159:Nat)=
        230*↑(arrange u++l).length+159 by rw [List.length_append,span];unfold base;omega,literal]
  have q : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 := by omega
  obtain ⟨j,hj⟩ := i;dsimp only at q ⊢
  rcases q with rj|rj|rj|rj|rj|rj|rj|rj <;> subst j
  · exact r [] _ _
  · exact r [a,e,g,c] _ _
  · exact r [a,e,g] _ _
  · exact r [a,e,g,c,b,f] _ _
  · exact r [a] _ _
  · exact r [a,e,g,c,b] _ _
  · exact r [a,e] _ _
  · exact r [a,e,g,c,b,f,d] _ _

end Rule30.TrackFugue
