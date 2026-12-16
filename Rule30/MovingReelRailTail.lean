import Rule30.MovingReelRailPulse

/-! A concrete fourteen-cell field supplies an endless series of
toggle contacts. The traveling register alternates physical phase
while preserving its one bit of payload. -/
namespace Rule30.MovingReel
open Packet
open Routing.Op (LeftEq)
open ForwardLoom.Braid (view view_run)

def railTail : Row := fun j =>
  if j< -31 then field 12 j else if j<0 then (0x3f7e0457:Nat).testBit (j+31).toNat else false

theorem railTail.present : (railPort true).Present railTail := by
  have q : ∀ i : Fin 16,(railPort true).bits.testBit i.val=railTail (-16+i.val) := by decide
  intro i h
  exact q ⟨i,h⟩

theorem railTail.turn : LeftEq ((railPort true).turn railTail) railTail := by
  have a : ∀i : Fin 55,(0x3f7e045719786:Nat).testBit i.val=railTail (-51+↑i.val) :=
    by decide +kernel
  have b : Has railTail (-51) 55 0x3f7e045719786 := fun i l => a ⟨i,l⟩
  have e := (b.after (m:=35) 10 (by decide)).replace (m:=35) (b:=0x3f7e04571)
    (by decide) (by decide +kernel)
  have f : ∀i : Fin 35,(0x3f7e04571:Nat).testBit i.val=railTail (-35+↑i.val) :=
    by decide +kernel
  intro i l
  change run railTail 10 (i+10-16)=railTail i
  by_cases u : -35≤i
  · have z := (e (i+35).toNat (by omega)).symm.trans (f ⟨(i+35).toNat,by omega⟩)
    simpa only [show (-51:Int)+↑(10:Nat)+↑(i+35).toNat=i+10-16 by omega,
      show (-35:Int)+↑(i+35).toNat=i by omega] using z
  have q : run railTail 10 (i+10-16)=run (field 12) 10 (i+10-16) := by
    apply light_cone
    intro j _ g
    exact if_pos (by omega)
  rw [q,field.orbit,railTail,if_pos (by omega),field,field,
    show (12+5*↑(10:Nat)-(i+10-16))%14=(12-i)%14 by omega]

theorem railTail.load : LeftEq railTail ((railPort true).load railTail) := by
  obtain ⟨p,h⟩ := Routing.Op.ready (railPort.safe true) railTail
  intro i l
  apply Routing.Op.recover (n:=(-i).toNat) (railPort.safe true) railTail.present p _
    i (by change -(↑(16+(-i).toNat):Int)≤i;omega) l
  exact (railTail.turn.trans h.symm).pins _

def streamAt (x : Row) (k : Nat) := view (run x (10*k)) (-6*↑k)
def Toggling (x : Row) (v : Bool) := LeftEq x railTail ∧ (showBit v).placed x

variable {x : Row} {v : Bool}

theorem Toggling.each (g : Toggling x v) (k : Nat) :
    Toggling (streamAt x k) (v ^^ decide (k%2=1)) := by
  induction k with
  | zero =>
    rw [show streamAt x 0=x by funext i;simp [streamAt,view,run]]
    simpa using g
  | succ k ih =>
    have a := railPort.go ih.2 (datum.ok _) (ih.1.trans railTail.load)
    have e : CyclicScan.Twin.after (streamAt x k) 10 (-6)=streamAt x (k+1) := by
      funext i
      rw [streamAt,CyclicScan.Twin.after,streamAt,view_run,view,view,view,←run_add]
      congr 1 <;> omega
    rw [e,readPort.bit] at a
    by_cases b : k%2=1
    · simpa [Toggling,b,show (k+1)%2=0 by omega] using a
    simpa [Toggling,b,show (k+1)%2=1 by omega] using a

theorem Toggling.literal (g : Toggling x v) (k : Nat) :
    let t := 10*k
    let j : Int := -6*↑k
    run x t (j-1)=false ∧ ∀i : Fin 3,run x t (j+i.val)=(v ^^ decide (k%2=1)) := by
  have r := g.each k
  refine ⟨r.1 (-1) (by decide),?_⟩
  intro i
  have h (a : Bool) (j : Fin 3) :
      (pins (showBit a).a (showBit a).b (showBit a).c).testBit j.val=a := by decide +revert
  have u := r.2 i.val i.isLt
  rw [Int.zero_add,h _ i] at u
  exact u.symm

end Rule30.MovingReel
