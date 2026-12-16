import Rule30.MovingReelSandCode

/-!
One invariant at every return, with all the unread data present in
a stationary spatial code. A return takes exactly 143 ordinary ticks.
-/
namespace Rule30.MovingReel.Sand
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race hiding State done
open Rotor.Front.Pair.Compass.Queue.Flare (first lit)
open Cancel.Feedback hiding done
open Cascade (Low Ready gap layout reference pull splice)
open Spark (slots clock dates key done seed Port)

def Stored (z : Row) (u : Word) (a : Bool) :=
  ∃x s n,Port x s n u a ∧ run x (clock n)=z

variable {x y z : Row} {n s t : Nat} {u v : Word} {a b : Bool}

theorem initial (u : Word) : Stored (code u) u false := by
  have e := flow (s:=0) (n:=0) (t:=clock 0) (Nat.zero_le _) (Nat.le_refl _) u
  rw [Nat.sub_zero] at e
  exact ⟨_,_,_,Spark.start u,e⟩

theorem lower (h : Port x s n u a) : Low (run x (clock n)) (code u) := by
  have l : s≤clock n := Nat.le_trans (Nat.le_add_right _ _) h.room
  rw [code,normalize 0 n,←flow l (Nat.le_refl _)]
  conv => lhs;rw [←Nat.add_sub_of_le l,run_add]
  cases a
  · rw [h.openField]
    exact fun _ _=>rfl
  rw [field]
  rcases Spark.yet n u with r|⟨i,ns,r,g⟩
  · have e := h.ready
    rw [r] at e
    intro j p
    rw [r,layout,←run_add (x:=ether),periodic,(Cancel.Feedback.heldAfter e.empty
      (by omega) (clock n-s)).1 _ p]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    unfold Cancel.color
    omega
  have w : clock n≤visit 0 (key i) := by
    change clock n≤clock i
    rw [(dates _).1,(dates _).1];omega
  have e := h.ready
  rw [r] at e
  rw [r,layout]
  exact (e.mount (Nat.le_trans l w)).below (by unfold gap finish;omega)

theorem Stored.read (h : Stored z u a) : z 9=a ∧ Low z (code u) := by
  obtain ⟨x,s,n,p,rfl⟩ := h
  have l := p.room
  exact ⟨(p.hold (by omega) (Nat.le_refl _) (by rw [(dates n).1];omega)).2,lower p⟩

theorem Stored.pins (h : Stored z (b::u) a) : z 9=a ∧ z 5=b := by
  exact ⟨h.read.1,(h.read.2 5 (by decide)).trans (firstBit _ _)⟩

theorem Stored.unique (h : Stored z u a) (g : Stored z v b) (l : u.length=v.length) :
    a=b ∧ u=v := by
  refine ⟨h.read.1.symm.trans g.read.1,injective l ?_⟩
  funext j
  by_cases w : j<6
  · rw [←h.read.2 _ w,←g.read.2 _ w]
  rw [above _ (by omega),above _ (by omega)]

theorem Stored.carry (h : Stored z (b::u) a) : run z 11 6=(a && b) := by
  obtain ⟨x,s,n,p,rfl⟩ := h
  rw [←run_add,gap11]
  exact p.logic.1

theorem Stored.next (h : Stored z (b::u) a) (e : (a && b)=false) :
    Stored (run z 143) u (a || b) := by
  obtain ⟨x,s,n,p,rfl⟩ := h
  obtain ⟨t,_,g⟩ := p.returned e
  exact ⟨_,_,_,g,by rw [←run_add,(dates _).1,(dates _).1];congr 1⟩

theorem Stored.exit (h : Stored z (true::u) true) : first z 20 := by
  obtain ⟨x,s,n,p,rfl⟩ := h
  have e := p.exit
  rw [show 477+143*n=clock n+20 by rw [(dates _).1];omega] at e
  exact ⟨by rw [←run_add];exact e.1,fun t l=>by rw [←run_add];exact e.2 _ (by omega)⟩

end Rule30.MovingReel.Sand
