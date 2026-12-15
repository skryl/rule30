import Rule30.WatchHeadCanalFerryShield

/-! Two independent adjacent controls test equality. The held
bit can survive a whole list of tests. A single mismatch clears
it. Every cell strictly below the new bit has a future independent
of all three operands. -/
namespace Rule30.Cable.Duplex
open Center.Reverse (word short)
open Center (word_bit)
open Watched.Control.Motion.Vault.Ray (walk)
open Dual.Guard (move splitWord same)
open Ferry (Below)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option maxRecDepth 4500

abbrev Pair := Bool × Bool
def act (p : Pair) (r : Bool) := r && (p.1 == p.2)
def hold : Pair := (false,false)
def plate (p : Pair) := 0x467+2048*p.1.toNat+4096*p.2.toNat
def read (x : Row) (m : Int) : Pair := (x (m-7),x (m-6))
def Ready (x : Row) (m : Int) (p : Pair) := word x (m-18) 18=plate p
def Cap (x : Row) (m : Int) := word x (m-2) 2=0

theorem table : ∀a b : Bool,∀u : Fin 8,
    walk (plate (a,b)+2^18*u.val) 9%8 =
      4*(act (a,b) (u.val.testBit 0)).toNat := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem mask : ∀l : Fin 128,∀a b : Bool,
    walk (l.val+128*plate (a,b)) 9%128 =
      walk (l.val+128*plate hold) 9%128 := by
  decide +kernel

variable {m : Int} {x y : Row} {p q : Pair}

theorem Ready.controls (h : Ready x m p) : read x m=p := by
  unfold Ready at h
  have f := word_bit x (m-18) (show 11<18 by decide)
  have g := word_bit x (m-18) (show 12<18 by decide)
  rw [h,show m-18+↑(11:Nat)=m-7 by omega] at f
  rw [h,show m-18+↑(12:Nat)=m-6 by omega] at g
  rw [read,←f,←g]
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem Ready.cap (h : Ready x m p) : Cap x m := by
  unfold Ready at h
  rw [splitWord _ _ 16 2,show m-18+↑(16:Nat)=m-2 by omega] at h
  have f : plate p<65536 := by
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  unfold Cap;omega

theorem Ready.packet (h : Ready x m p) :
    word (run x 9) (m-9) 3=4*(act p (x m)).toNat := by
  unfold Ready at h
  have g := table p.1 p.2 ⟨word x m 3,short ..⟩
  dsimp only at g
  rw [word_bit _ _ (by decide : 0<3),Int.natCast_zero,Int.add_zero] at g
  rw [show m-9=m-18+↑(9:Nat) by omega,move _ _ 9 (w:=21) (by decide),
    splitWord _ _ 18 3,h,show m-18+↑(18:Nat)=m by omega]
  exact g

theorem Ready.head (h : Ready x m p) : Cap (run x 9) (m-7) := by
  rw [Cap,show m-7-2=m-9 by omega,←Dual.Guard.crop _ _ (show 2≤3 by decide),h.packet]
  cases act p (x m) <;> decide

theorem Ready.value (h : Ready x m p) : run x 9 (m-7)=act p (x m) := by
  have f := word_bit (run x 9) (m-9) (show 2<3 by decide)
  rw [h.packet,show m-9+↑(2:Nat)=m-7 by omega] at f
  rw [←f]
  cases act p (x m) <;> decide

theorem Ready.low (h : Ready x m p) :
    word (run x 9) (m-16) 7=walk (word x (m-25) 7+128*plate hold) 9%128 := by
  unfold Ready at h
  rw [show m-16=m-25+↑(9:Nat) by omega,move _ _ 9 (w:=25) (by decide),
    splitWord _ _ 7 18,show m-25+↑(7:Nat)=m-18 by omega,h]
  exact mask ⟨word x (m-25) 7,short ..⟩ p.1 p.2

theorem Ready.shadow (h : Ready x m p) (g : Ready y m q) (w : Below x y (m-7)) :
    Below (run x 9) (run y 9) (m-7) := by
  intro i l
  by_cases e : i<m-16
  · exact (Sluice.ordinary x (m-7) 9).west (x:=y) w 9 (by decide) i (by omega)
  by_cases u : i<m-9
  · obtain ⟨j,rfl⟩ : ∃j : Nat,i=m-16+↑j := ⟨(i-(m-16)).toNat,by omega⟩
    rw [←word_bit (run x 9) (m-16) (show j<7 by omega),
      ←word_bit (run y 9) (m-16) (show j<7 by omega),h.low,g.low,
      same (y:=y) (fun i _ s => w i (by omega))]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=m-9+↑j := ⟨(i-(m-9)).toNat,by omega⟩
  have a := h.head
  have b := g.head
  rw [Cap,show m-7-2=m-9 by omega] at a b
  rw [←word_bit (run x 9) (m-9) (show j<2 by omega),
    ←word_bit (run y 9) (m-9) (show j<2 by omega),a,b]

end Rule30.Cable.Duplex
