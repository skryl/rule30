import Rule30.TrackAcrePermutation

/-! Changing only the three X sites per group to the legal triple
for a new useful letter switches the entire corresponding Y plate.
The rest of the input, including every other group, is unrestricted.
This comparison covers four raw ticks. -/
namespace Rule30.TrackAcre
open Stage
open HiddenTile.Ivy.Fifo (Word)
open Packet (evolve)
set_option Elab.async false

private theorem cap (p a : Bool) (j : Fin 12) :
    (substitute p (Xsignals a)).testBit j.val=(evolve (panelBits p a) 41).testBit j.val :=
  by decide +revert +kernel

private theorem identical_tail (p a b : Bool) :
    evolve (panelBits p a) 41 >>> 4=evolve (panelBits p b) 41 >>> 4 := by
  decide +revert +kernel

theorem rewired (u v : Word) (a b : Bool) (f : Nat → Trio) (e : f u.length=Xsignals b)
    (j : Nat) (l : j<131) :
    let m := u.length+1+v.length
    let i := u.length
    let z := lane m i+↑j
    edit (run (code.row (u++a::v)) 40) X m f z=run (code.row (u++b::v)) 40 z := by
  have before := Xblock u v a
  have after := Xblock u v b
  dsimp only at before after ⊢
  rw [←(loc _ _).1,←after j l]
  by_cases c : j<12
  · have q := changed_X u v a f
    dsimp only at q
    rw [←q j c,e]
    exact cap _ _ ⟨j,c⟩
  have k := low X u.length
  rw [part _ _ _ _ u.length (by omega) _ (by omega) (by omega),override,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),←before j l]
  have h := congrArg (fun q : Nat => q.testBit (j-4)) (identical_tail (decide (u.length=0)) a b)
  dsimp only at h
  rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 4+(j-4)=j by omega] at h

theorem substitute_plate (u v : Word) (a b : Bool) (f : Nat → Trio) (e : f u.length=Xsignals b) :
    let m := u.length+1+v.length
    let x := edit (run (code.row (u++a::v)) 40) X m f
    sectionAt x (run x 4) m u.length=shown b := by
  let m := u.length+1+v.length
  let i := u.length
  let x := edit (run (code.row (u++a::v)) 40) X m f
  let y := code.row (u++b::v)
  have xbits (w : List Nat) (l : w.all (fun j => decide (j<131))=true) :
      w.map (fun j : Nat => x (lane m i+j))=w.map (fun j : Nat => run y 40 (lane m i+j)) :=
    List.map_congr_left fun j g => rewired u v a b f e j (of_decide_eq_true (List.all_eq_true.mp l j g))
  have ybits (w : List Nat) (l : w.all (fun j => decide (j<68))=true) :
      w.map (fun j : Nat => run x 4 (lane m i+4+j))=
      w.map (fun j : Nat => run y 44 (lane m i+4+j)) := by
    apply List.map_congr_left
    intro j g
    have c : j<68 := of_decide_eq_true (List.all_eq_true.mp l j g)
    rw [show 44=40+4 by rfl,run_add]
    apply light_cone
    intro z p q
    have t := rewired u v a b f e (z-lane m i).toNat (by omega)
    dsimp only at t
    have r : lane m i+↑(z-lane m i).toNat=z := by omega
    change x (lane m i+↑(z-lane m i).toNat)=run y 40 (lane m i+↑(z-lane m i).toNat) at t
    rwa [r] at t
  change sectionAt x (run x 4) m i=_
  rw [←writes u v b]
  dsimp only [sectionAt,writing]
  rw [xbits _ (by cases i <;> simp [Xfirst,rail]),xbits Xmore (by decide),
    ybits Yfirst (by decide),ybits Ymore (by decide)]

end Rule30.TrackAcre
