import Rule30.WatchHeadCanalMeterAlarm

/-! A fresh copy of a live orbit can be released on either
command of any lap. The other laps require no supplied inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
open Packet

def Intact (y : Nat → Row) (i : Nat) := Lower (y i) 0 (12+i)
def Clear (y : Nat → Row) := ∀i,Lower (y i) 41 (11+i)
def splice (y : Nat → Row) (m : Nat) (z : Row) (i : Nat) :=
  if i<m then y i else run z (i-m)
def interrupt (y : Nat → Row) (j : Nat) :=
  splice y (26*j) (trial (y (26*j)) 5 false)
def changeData (y : Nat → Row) (j : Nat) :=
  splice y (26*j+19) (trial (y (26*j+19)) (-2) false)

variable {x : Row} {y : Nat → Row} {t j : Nat}

theorem splice.left (l : t<j) : splice y j x t=y t := by
  rw [splice,if_pos l]

theorem splice.right : splice y j x (j+t)=run x t := by
  rw [splice,if_neg (by omega),Nat.add_sub_cancel_left]

theorem splice.same : splice y j x j=x := by
  rw [splice,if_neg (by omega),Nat.sub_self];rfl

theorem splice.after (i : Nat) : splice y j x (j+i)=run (splice y j x j) i := by
  rw [right,same]

theorem Intact.beating (h : Intact y t) : y t (-26)=beat t := h 26

theorem Intact.single (h : Intact y (26*j)) : Single (y (26*j)) true :=
  Meter.single (h.phase (by omega))

theorem Intact.stored (h : Intact y (26*j+19)) : Stored (y (26*j+19)) true :=
  pairHigh (h.phase (by omega))

theorem waiting (q : ∀i≤26*j,Intact y i)
    (r : ∀i<j,operand (y (26*i))=true) : Waiting y j := by
  refine ⟨fun k l => ?_,fun i h => (q i (by omega)).beating⟩
  refine ⟨(q _ (by omega)).single,r k l,(q _ (by omega)).stored.pair,?_⟩
  rw [←Nat.mul_succ]
  exact (q _ (by omega)).single

theorem active (q : ∀i,Intact y i) (r : ∀i,operand (y (26*i))=true) : Active y :=
  ⟨fun i => (waiting (j:=i+1) (fun k _ => q k) (fun k _ => r k)).1 i
    (Nat.lt_succ_self _),fun i => (q i).beating,fun _ => dormant (fun k _ => (q k).beating)⟩

theorem prior (p : Lower x 41 (11+t)) : Lower x 0 (12+t) :=
  p.west.phase (by omega)

theorem steady (p : Lower x 41 (11+26*j)) : Ready x true := by
  have a := p.phase (u:=11) (by omega)
  have e : ∀i : Fin 7,(frame true).testBit i.val=ground 11 (40-i.val) := by decide +kernel
  refine ⟨(prior p).phase (by omega),fun i l => ?_⟩
  rw [show (1:Int)+↑i=41-↑(40-i:Nat) by omega,a]
  exact e ⟨i,l⟩

theorem Clear.active (p : Clear y) : Active y :=
  Meter.active (fun i => prior (p i)) (fun i => (steady (p (26*i))).bit)

theorem Clear.stopAt (p : Clear y) (j : Nat) : Released (interrupt y j) j := by
  have u := ((steady (p (26*j))).set false).low
  refine release (waiting ?_ ?_) ?_ (fun _ => splice.after _)
  · intro i l
    rcases Nat.lt_or_eq_of_le l with v|rfl
    · rw [Intact,interrupt,splice.left v]
      exact prior (p _)
    rw [Intact,interrupt,splice.same]
    exact u.1.phase (by omega)
  · intro i l
    rw [interrupt,splice.left (by omega)]
    exact (steady (p _)).bit
  rw [interrupt,splice.same]
  exact u

theorem Clear.stopLater (p : Clear y) (j : Nat) :
    Waiting (changeData y j) j ∧ Remainder (changeData y j) j := by
  have u : Intact y (26*j+19) := prior (p _)
  have r (i : Nat) (l : i<26*j+19) : Intact (changeData y j) i := by
    rw [Intact,changeData,splice.left l]
    exact prior (p _)
  refine ⟨waiting (fun i v => r i (by omega)) ?_,reread (fun i v =>
    (r i v).beating) ?_ (fun _ => splice.after _)⟩
  · intro i l
    rw [changeData,splice.left (by omega)]
    exact (steady (p _)).bit
  rw [changeData,splice.same]
  exact u.stored.set false

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
