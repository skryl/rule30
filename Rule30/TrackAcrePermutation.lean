import Rule30.TrackAcreDirect

/-! A complete three-bit bijection on the four ticks from X to Y.
Assignments at all other groups may be made simultaneously. The
rightmost signal cell of the X plate is its zero rail. The rightmost
signal cell of the Y plate is its optional one rail. -/
namespace Rule30.TrackAcre
open Stage
open HiddenTile.Ivy.Fifo (Word)
open Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 140000


def Xsignals (a : Bool) : Trio := (!a,a,a)
def Ysignals (a : Bool) : Trio := (a,!a,a)

def substitute (p : Bool) (q : Trio) : Nat :=
  (if p then 0x3c1 else 0x562) ||| (q.1.toNat <<< 3) ||| (q.2.1.toNat <<< 2) |||
    (q.2.2.toNat <<< rail p)

def permute (p : Bool) (q : Trio) : Trio :=
  let d := evolve (substitute p q) 4
  (d.testBit 3,d.testBit 2,d.testBit 0)

theorem formula (p a b c : Bool) :
    permute p (a,b,c)=(!a,!b,c ^^ ((a && b) || (p && !a && !b))) := by decide +revert +kernel

theorem permutes (p : Bool) (x y : Trio) (h : permute p x=permute p y) : x=y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := y
  rw [formula,formula] at h
  simp only [Prod.mk.injEq,Bool.not_inj] at h
  have aa : a=d := Bool.not_inj h.1
  have bb : b=e := Bool.not_inj h.2.1
  subst d e
  have t := h.2.2
  rw [(show ∀r s u : Bool,(r ^^ u)=(s ^^ u) → r=s by decide) _ _ _ t]

theorem onto (p : Bool) (y : Trio) : ∃x,permute p x=y := by
  obtain ⟨a,b,c⟩ := y
  refine ⟨(!a,!b,c ^^ ((!a && !b) || (p && a && b))),?_⟩
  rw [formula]
  decide +revert

theorem legal (p a : Bool) : permute p (Xsignals a)=Ysignals a := by decide +revert +kernel

private def packed (p a : Bool) : Nat :=
  if p then (if a then 0x3c7 else 0x3c9) else (if a then 0x567 else 0x56a)

private theorem pack (p a : Bool) (j : Fin 12) :
    (packed p a).testBit j.val=(evolve (panelBits p a) 41).testBit j.val :=
  by decide +revert +kernel

private theorem fixed (p a b c d : Bool) (j : Fin 12) :
    (substitute p (b,c,d)).testBit j.val=
      if j.val=3 then b else if j.val=2 then c else if j.val=rail p then d
      else (evolve (panelBits p a) 41).testBit j.val := by
  rw [←pack p a j]
  decide +revert +kernel

theorem Xblock (u v : Word) (a : Bool) :
    let m := u.length+1+v.length
    let x := run (code.row (u++a::v)) 40
    Has x (base X m u.length) 131 (evolve (panelBits (decide (u.length=0)) a) 41) := by
  have q := window_bits u v a 40 (by decide)
  dsimp only at q
  rw [show ∀z : Int,z-3+↑(40:Nat)=z+↑(40:Nat)-3 by intro;omega] at q
  exact q

theorem changed_X (u v : Word) (a : Bool) (f : Nat → Trio) :
    let m := u.length+1+v.length
    let x := run (code.row (u++a::v)) 40
    let i := u.length
    Has (edit x X m f) (base X m i) 12 (substitute (decide (i=0)) (f i)) := by
  dsimp only
  intro j l
  rw [part _ _ _ _ u.length (by omega) _ (by omega) (by omega),override]
  have g := fixed (decide (u.length=0)) a (f u.length).1
    (f u.length).2.1 (f u.length).2.2 ⟨j,l⟩
  have q := Xblock u v a
  dsimp only at g q
  rw [show (f u.length)=( (f u.length).1, (f u.length).2.1, (f u.length).2.2) from rfl] at *
  rw [g,q j (by omega)]
  simp only [Int.add_right_inj,bottom,Int.ofNat_inj,show (↑j:Int)=3 ↔ j=3 by omega,
    show (↑j:Int)=2 ↔ j=2 by omega]

theorem transfer (u v : Word) (a : Bool) (f : Nat → Trio) :
    let m := u.length+1+v.length
    let x := run (code.row (u++a::v)) 40
    let i := u.length
    inspect (run (edit x X m f) 4) Y m i=permute (decide (i=0)) (f i) := by
  have q := (changed_X u v a f).after (m:=4) 4 (by decide)
  rw [show ∀m i,base X m i+↑(4:Nat)=base Y m i by
    intro m i;rw [(loc m i).1,(loc m i).2];omega] at q
  dsimp only [inspect,permute,bottom]
  rw [q 3 (by decide),q 2 (by decide),q 0 (by decide)]
  rfl

theorem available (u v : Word) (a : Bool) :
    let m := u.length+1+v.length
    let x := code.row (u++a::v)
    inspect (run x 40) X m u.length=Xsignals a ∧
    inspect (run x 44) Y m u.length=Ysignals a := by
  have g := Xblock u v a
  have h := window_bits u v a 44 (by decide)
  dsimp only at g h
  rw [show ∀z : Int,z-3+↑(44:Nat)=z+↑(44:Nat)-3 by intro;omega] at h
  have d : ∀p a : Bool,
      let v := evolve (panelBits p a) 41
      let w := evolve (panelBits p a) 45
      (v.testBit 3,v.testBit 2,v.testBit (rail p))=Xsignals a ∧
      (w.testBit 3,w.testBit 2,w.testBit 0)=Ysignals a := by decide +kernel
  have r := d (decide (u.length=0)) a
  dsimp only at r
  rw [g 3 (by decide),g 2 (by decide),g (rail (decide (u.length=0))) (by unfold rail;split <;> decide),
    h 3 (by decide),h 2 (by decide),h 0 (by decide)] at r
  exact r

end Rule30.TrackAcre
