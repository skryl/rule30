import Rule30.HiddenTileIvyBudZero

/-! The first live input to the immediate right of a stationary clock.
The two high packets give identical clock traces and different inputs. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Willow (Slot older newer)
open Rotor.Front.Pair.Compass (stock)
open Ruler (frame)
open Packet (evolve)

def on (b : Bool) : Slot := Willow.pair true b
def earlyBit (i : Slot) (t k : Nat) := (evolve (packed i) t).testBit (396+k-t)

variable {x y z : Row} {i j : Slot} {b c : Bool} {t k : Nat}

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

private theorem opening : ∀i : Slot, ∀t : Fin 8, earlyBit i t.val 0=earlyBit 0 t.val 0 := by
  decide +kernel

private theorem breakBit : ∀i : Slot, earlyBit i 8 0=(!older i) := by decide +kernel

private theorem first : ∀b : Bool, ∀t : Fin 68,
    earlyBit (on b) t.val 0=earlyBit 2 t.val 0 ∧
    earlyBit (on b) t.val 1=earlyBit 2 t.val 1 := by decide +kernel

private theorem three : ∀b : Bool, ∀k : Fin 3,
    earlyBit (on b) (68+2*k.val) 0=true ∧
    earlyBit (on b) (68+2*k.val) 1=b := by decide +kernel

theorem read (g : Corridor x 16999 i) (a : t<77) (d : k≤1) :
    run x t (-4+↑k)=earlyBit i t k := by
  obtain ⟨_,w,h,e⟩ := g
  have z := Ruler.same e t (-4+↑k-↑t) (by unfold rail;omega)
  rw [frame,frame,Int.sub_add_cancel] at z
  rw [z,earlyBit,h.raw.after (m:=398-t) t (by omega) _ (by omega)]
  congr 1
  omega

theorem openSame (g : Corridor x 16999 i) (h : Corridor y 16999 j) (a : t<8) :
    run x t (-4)=run y t (-4) := by
  rw [←show (-4:Int)+↑(0:Nat)= -4 by decide, read g (by omega) (by decide),
    read h (by omega) (by decide),opening i ⟨t,a⟩,opening j ⟨t,a⟩]

theorem sense (g : Corridor x 16999 i) : run x 8 (-4)=(!older i) := by
  exact (read (t:=8) (k:=0) g (by decide) (by decide)).trans (breakBit i)

theorem touch (g : Corridor x 16999 (on b)) (a : k<3) :
    run x (68+2*k) (-4)=true ∧ run x (68+2*k) (-3)=b := by
  exact ⟨(read (k:=0) g (by omega : 68+2*k<77) (by decide)).trans (three b ⟨k,a⟩).1,
    (read (k:=1) g (by omega : 68+2*k<77) (by decide)).trans (three b ⟨k,a⟩).2⟩

theorem near (g : Corridor x 16999 (on b)) (h : Corridor y 16999 (on c)) (a : t<68) :
    run x t (-3)=run y t (-3) := by
  rw [←show (-4:Int)+↑(1:Nat)= -3 by decide, read g (by omega) (by decide),
    read h (by omega) (by decide),(first b ⟨t,a⟩).2,(first c ⟨t,a⟩).2]

theorem stable (g : Corridor x 16999 (on b)) (l : 68≤t) (h : rail 16999-2≤ -4-↑t) :
    run x t (-4)=stock (86+t) (-4-↑t) := by
  obtain ⟨_,w,r,e⟩ := g
  have q : tick (on b)≤68 ∧ -4-↑(tick (on b))≤gap (on b)-3+1 := by
    cases b <;> decide
  have a := Ash.corridor r.begins (r:=t-tick (on b)) (i:= -4-↑t) (by omega)
  rw [←Ruler.add,show tick (on b)+(t-tick (on b))=t by omega,
    show 86+tick (on b)+(t-tick (on b))=86+t by omega,←Ruler.same e _ _ h,
    frame,Int.sub_add_cancel] at a
  exact a

theorem high (g : Launched x 16999 (on b) z) (h : Launched y 16999 (on c) z)
    (a : t≤170493) : run x t (-4)=run y t (-4) := by
  by_cases l : t<68
  · rw [←show (-4:Int)+↑(0:Nat)= -4 by decide, read g.free (by omega) (by decide),
      read h.free (by omega) (by decide),(first b ⟨t,l⟩).1,(first c ⟨t,l⟩).1]
  by_cases d : rail 16999-2≤ -4-↑t
  · rw [stable g.free (by omega) d,stable h.free (by omega) d]
  by_cases u : t≤date 16999
  · have e := g.lower h u (-4-↑t) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at e
  rw [show t=date 16999+(t-date 16999) by omega,run_add,run_add y]
  apply light_cone
  intro j _ v
  have e := g.lower h (Nat.le_refl _) (j-↑(date 16999)) (by unfold rail date at *;omega)
  rwa [frame,frame,Int.sub_add_cancel] at e

end Rule30.HiddenTile.Ivy.Rim
