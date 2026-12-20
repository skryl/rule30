import Rule30.HiddenFollowReturnInput

/-!
A one-cell input changes the carrier phase. At each passage a fixed
five-site by eight-tick rectangle contains all sixteen Boolean
functions of that one input and the next independently stored bit.
The positions are the same for both phases. In particular the half
adder is visible at adjacent sites on a single ordinary row.
-/
namespace Rule30.HiddenFollow.Loop
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def tap : Nat → Nat × Nat
  | 0 => (17,67)
  | 1 => (11,75)
  | 2 => (14,72)
  | 3 => (14,73)
  | 4 => (13,73)
  | 5 => (15,72)
  | 6 => (11,76)
  | 7 => (13,74)
  | 8 => (12,74)
  | 9 => (11,77)
  | 10 => (12,73)
  | 11 => (18,67)
  | 12 => (15,71)
  | 13 => (12,76)
  | 14 => (12,75)
  | _ => (11,74)

def truth (i : Nat) (a b : Bool) := i.testBit (3-(2*a.toNat+b.toNat))

def delay (a : Bool) := 17*a.toNat
def tickAt (n i : Nat) := 69+68*n+(tap i).1
def siteAt (n i : Nat) : Int := -87-10*↑n+↑(tap i).1+↑(tap i).2

set_option maxHeartbeats 5000000 in
theorem panel : ∀ a b, ∀ i : Fin 16,
    let t := (tap i.val).1
    let k := (tap i.val).2
    11≤t ∧ t≤18 ∧ 84≤t+k ∧ t+k≤88 ∧
    if t<delay a then k<78 ∧ (bottom b (51+t)).testBit k=truth i.val a b
    else
      let r := Relay.table b (t-delay a)
      78+k<78+r.bits ∧ Enough r ∧ r.low.testBit k=truth i.val a b := by
  decide +kernel

theorem all (a : Bool) (w : Data) (n i : Nat) (l : i<16) :
    run (install a false w) (tickAt n i) (siteAt n i)=truth i a (w n) := by
  let t := (tap i).1
  let k := (tap i).2
  obtain ⟨_,u,_,_,f⟩ := panel a (w n) ⟨i,l⟩
  dsimp only at u f
  rw [tickAt,siteAt,show -87-10*(n:Int)+↑(tap i).1+↑(tap i).2=
    (-156-78*↑n+↑k)+↑(69+68*n+(tap i).1:Nat) by unfold k;omega,←frame]
  by_cases r : t<delay a
  · rw [if_pos r] at f
    have e : a=true := by cases a <;> first | rfl | exact False.elim (Nat.not_lt_zero _ r)
    subst a
    have h : 51+t≤68 := by change t<17 at r;omega
    have q := lower (((later w n).strip (51+t) h).1)
    rw [←Ruler.add,show 18+68*n+(51+t)=69+68*n+(tap i).1 by unfold t;omega,
      show anchor n-78-78= -156-78*↑n by unfold anchor;omega,
      show Relay.tail (fun z => push false w (z+n)) 0=w n by
        rw [Relay.tail,Nat.zero_add,Nat.add_comm 1 n,push]] at q
    exact (q k f.1).trans f.2
  rw [if_neg r] at f
  have v : t-delay a≤68 := by unfold t;omega
  have q := ((wave a w n).strip (t-delay a) v).2
  rw [←Ruler.add,show arrival a+68*n+(t-delay a)=69+68*n+(tap i).1 by
    unfold arrival delay t at *;omega,show -78-78*(n:Int)-78= -156-78*↑n by omega,Nat.zero_add] at q
  have d := common f.2.1 q
  exact (d k (Nat.lt_of_add_lt_add_left f.1)).trans f.2.2

theorem add (a : Bool) (w : Data) (n : Nat) :
    let z := run (install a false w) (80+68*n)
    z (-1-10*↑n)=(a && w n) ∧ z (-10*↑n)=(a ^^ w n) ∧
    z (1-10*↑n)=(!(a ^^ w n)) := by
  have h (i : Nat) (l : i<16) := all a w n i l
  have x := h 1 (by decide)
  have y := h 6 (by decide)
  have z := h 9 (by decide)
  rw [show tickAt n 1=80+68*n by change 69+68*n+11=_;omega,
    show siteAt n 1= -1-10*↑n by change -87-10*(n:Int)+↑(11:Nat)+↑(75:Nat)=_;omega] at x
  rw [show tickAt n 6=80+68*n by change 69+68*n+11=_;omega,
    show siteAt n 6= -10*↑n by change -87-10*(n:Int)+↑(11:Nat)+↑(76:Nat)=_;omega] at y
  rw [show tickAt n 9=80+68*n by change 69+68*n+11=_;omega,
    show siteAt n 9=1-10*↑n by change -87-10*(n:Int)+↑(11:Nat)+↑(77:Nat)=_;omega] at z
  exact ⟨x.trans ((show ∀ a b : Bool, truth 1 a b=(a && b) by decide) _ _),
    y.trans ((show ∀ a b : Bool, truth 6 a b=(a ^^ b) by decide) _ _),
    z.trans ((show ∀ a b : Bool, truth 9 a b=(!(a ^^ b)) by decide) _ _)⟩

end Rule30.HiddenFollow.Loop
