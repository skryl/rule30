import Rule30.LampStopSailChart

/-!
A complete X or Y tape on one row. Omit vacant slots as usual. All
nonleading slots come from the returned tickets. The lead pair is
supplied by the trit, precisely when the high count was even.
-/
namespace Rule30.LampStop.Sail
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1900000

def collect (x : Row) (m l j : Nat) (p y : Bool) (k : Nat) : Nat → Word
  | 0 => []
  | r+1 => read (part x m l j k) p y ++ collect x m l j p y (k+1) r

def project (x : Row) (l n j : Nat) (y : Bool) : Window.Config :=
  let m := width l n
  let g := bank x l n j
  let p := !g 4
  ⟨Weave.slot p,lead g (part x m l j 0) p y ++ collect x m l j p y 1 (slots l-1)⟩

theorem add (p y b : Bool) (k : Nat) :
    item p y b ++ Lanes.text p y (letters k)=
    Lanes.text p y (letters (k+b.toNat)) := by
  cases b
  · rfl
  rw [Bool.toNat_true,show letters (k+1)=pair++letters k from rfl,Lanes.text_append]
  rfl

theorem allSlots {x : Row} {w : Word} {m l j k : Nat} (p y : Bool)
    (h : ∀i b,w[i]?=some b → part x m l j (k+i)=data b) :
    collect x m l j p y k w.length=Lanes.text p y (letters (w.count true)) := by
  induction w generalizing k with
  | nil => cases y <;> rfl
  | cons b w ih =>
    have t : part x m l j k=data b := h 0 b rfl
    have g : ∀i a,w[i]?=some a → part x m l j (k+1+i)=data a := by
      intro i a e
      rw [show k+1+i=k+(i+1) by omega]
      exact h (i+1) a (by simpa using e)
    rw [List.length_cons,collect,t,chart,ih g,add,show (b::w).count true=w.count true+b.toNat by
      cases b <;> simp]

theorem total (bs : Word) :
    (Shuttle.stream bs).tail.count true+(Shuttle.parity bs).toNat=Shuttle.amount bs/2*2 := by
  have u : (Shuttle.stream bs).tail.count true+1=Shuttle.amount bs := by
    rw [←Shuttle.count,←List.count_cons_self];rfl
  have w := Shuttle.total bs
  unfold Shuttle.parity
  by_cases a : bs.count false%2=0
  · rw [decide_eq_true a,Bool.toNat_true];omega
  rw [decide_eq_false a,Bool.toNat_false];omega

theorem displayed {n j : Nat} (a : j≤n) (bs : Word) (y : Bool) :
    project (run ((code n).row bs) (atTime bs.length j)) bs.length n j y=
      (⟨Weave.slot (Shuttle.parity bs),
        Lanes.text (Shuttle.parity bs) y (letters (Shuttle.amount bs/2*2))⟩ : Window.Config) := by
  let w := (Shuttle.stream bs).tail
  let x := run ((code n).row bs) (atTime bs.length j)
  have h : ∀i b,w[i]?=some b →
      part x (width bs.length n) bs.length j (1+i)=data b := by
    intro i b u
    rw [Nat.add_comm]
    exact returned n j bs (i+1) b (by simpa [w] using u)
  have size : slots bs.length-1=w.length := by
    rw [show w=(Shuttle.stream bs).tail from rfl,
      List.length_tail,Shuttle.length];rfl
  obtain ⟨c,g⟩ := frontChart (Shuttle.parity bs) y
  have r := returned n j bs 0 true rfl
  simp only [project,fresh a bs,g,r,c,size]
  have m := allSlots (Shuttle.parity bs) y h
  unfold w x at m
  unfold w
  rw [m,add,total]

theorem epoch {n j : Nat} (a : j≤n) (bs : Word) (y : Bool) :
    project (run ((code n).row bs) (atTime bs.length j)) bs.length n j y=
      Code.epoch (Shuttle.source bs) (3+y.toNat) := by
  rw [displayed a]
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,Shuttle.third];rfl
  rw [Bool.toNat_true,Code.epoch,Shuttle.third,Weave.first];rfl

end Rule30.LampStop.Sail
