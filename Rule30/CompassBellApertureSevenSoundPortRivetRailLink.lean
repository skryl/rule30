import Rule30.CompassBellApertureSevenSoundPortRivetRail

/-! One inverse fit below the current controls installs any
desired next board. Its construction uses a fixed zero pair
regardless of the actual pair or the register value. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Rail
open Center.Reverse (short)
open Center.Reverse renaming word → window
open Center (word_bit)

def join (m : Int) (x y : Row) : Row := fun i=>if i<m then x i else y i
def top (m : Int) (p : Op) : Row := fun i=>(plate p).testBit (i-(m-14)).toNat
def anchor (m : Int) (y : Row) := Latch.fit (top m hold) 8 (m-7) y
def link (m : Int) (p : Op) (y : Row) := join (m-14) (anchor m y) (top m p)
def output (m : Int) (p : Op) (x : Row) := run (join m (top m p) x) 8

variable {m : Int} {x y : Row} {p : Op}

theorem Ready.below (h : Ready x m p) (g : Below y x m) : Ready y m p :=
  (Cable.Dual.Guard.same (fun i _ l=>g i (by omega))).trans h

theorem topReady (m : Int) (p : Op) : Ready (top m p) m p := by
  unfold Ready
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases a : j<14
  · rw [word_bit _ _ a,top,show (m-14+↑j-(m-14)).toNat=j by omega]
  have l := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt a)
  have k : plate p<2^14 := by
    rcases p with ⟨b,c⟩
    cases b <;> cases c <;> decide +kernel
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) l),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k l)]

theorem ready (m : Int) (p : Op) (y : Row) : Ready (link m p y) m p := by
  unfold Ready
  rw [Cable.Dual.Guard.same (y:=top m p) (fun i l _=>by rw [link,join,if_neg (by omega)])]
  exact topReady m p

theorem anchored (m : Int) (y : Row) :
    Below (run (anchor m y) 8) y (m-6) ∧ Ready (anchor m y) m hold := by
  obtain ⟨a,b⟩ := Latch.fitted (top m hold) 8 (m-7) y
  refine ⟨fun i l=>(congrFun a i).trans (if_pos (by omega)),?_⟩
  unfold Ready
  rw [Cable.Dual.Guard.same (x:=anchor m y) (y:=top m hold) (fun i l _=>b 0 (by decide) i (by omega))]
  exact topReady m hold

theorem frozen (m : Int) (p q : Op) (y : Row) : Below (link m p y) (link m q y) (m-2) := by
  intro i l
  rw [link,link,join,join]
  split
  · rfl
  have z : ∀a b c d : Bool,∀j : Fin 12,
      (plate (a,b)).testBit j.val=(plate (c,d)).testBit j.val := by decide +kernel
  exact z p.1 p.2 q.1 q.2 ⟨(i-(m-14)).toNat,by omega⟩

theorem western (g : Below x (link m p y) m) :
    Below (run x 8) y (m-6) ∧ run x 8 (m-6)=act p (x m) := by
  have a := (ready m p y).below g
  obtain ⟨u,v⟩ := anchored m y
  have b : Below x (anchor m y) (m-2) := by
    intro i l
    rw [g i (by omega),frozen m p hold y i l,link,join]
    split
    · rfl
    exact ((Latch.fitted (top m hold) 8 (m-7) y).2 0 (by decide) i (by omega)).symm
  exact ⟨fun i l=>(a.shadow v b i l).trans (u i l),a.value⟩

theorem recover (m : Int) (p : Op) (x y : Row) :
    run (join m (link m p y) x) 8=join (m-6) y (output m p x) := by
  funext i
  conv => rhs;rw [join]
  split
  · rename_i l
    exact (western (p:=p) (x:=join m (link m p y) x) (fun _ a=>if_pos a)).1 i l
  have q : ∀j>m-15,join m (link m p y) x j=join m (top m p) x j := by
    intro j l
    rw [join,join,link,join,if_neg (show ¬j<m-14 by omega)]
  exact Pin.east q _ i (by omega)

end Rail

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
