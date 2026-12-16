import Rule30.FlareTrackCoincideLink
import Rule30.CompassQueueFlareRounds

/-! An exact autonomous replay certificate. No boundary input or later edit is supplied. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (pre pre_bit zeroes zeroes_bit full full_bit)
set_option Elab.async false
variable {x : Row} {m t i n z : Nat} {b : Bool}

open Fast (Top)

def board (m y : Nat) : Row := fun j =>
  if j<siteAt m then bit (15+(j-siteAt m)) else y.testBit (j-siteAt m).toNat

theorem installed (m z : Nat) (r : ready.testBit (z%65536)=true) : Armed (board m z) m := by
  have g : Top (board m z) (siteAt m) z := by
    intro i
    rw [board,if_neg (by omega),show (siteAt m+↑i-siteAt m).toNat=i by omega]
  refine ⟨fun _ h => if_pos h,?_⟩
  rw [Rounds.packed g]
  exact r

theorem upper (m z : Nat) : Top (board m z) (siteAt m) z := by
  intro i
  rw [board,if_neg (by omega),show (siteAt m+↑i-siteAt m).toNat=i by omega]

def edge (t : Nat) : Bool := (0x6fb:Nat).testBit t
def walk (y : Nat) : Nat → Nat
  | 0 => y
  | t+1 => Watched.tick (edge t) (walk y t)

private theorem west (b : t<11) : edge t=bit (clock t-1) := by
  have h : ∀j:Fin 11,edge j.val=bit (clock j.val-1) := by decide +kernel
  exact h ⟨t,b⟩

theorem path (h : Armed x m) (g : Top x (siteAt m) z) (b : t≤11) :
    Top (run x t) (siteAt m) (walk z t) := by
  induction t with
  | zero => exact g
  | succ t ih =>
    have f := ih (by omega)
    have u := (reached h (t:=t) (by omega)).1
    intro i
    cases i with
    | zero =>
      rw [run,Rule30.step,walk,Watched.tick_zero,Int.natCast_zero,Int.add_zero,
        u _ (by omega),show clock t+(siteAt m-1-siteAt m)=clock t-1 by omega,
        west (by omega),show run x t (siteAt m)= (walk z t).testBit 0 from (by simpa using f 0),
        show run x t (siteAt m+1)= (walk z t).testBit 1 by simpa using f 1]
    | succ i =>
      rw [run,Rule30.step,walk,Watched.tick_next,
        show siteAt m+↑(i+1:Nat)-1=siteAt m+↑i by omega,
        show siteAt m+↑(i+1:Nat)+1=siteAt m+↑(i+2:Nat) by omega,f i,f (i+1),f (i+2)]

def value (x : Row) (m : Nat) :=
  (left x m).toNat+2*(middle x m).toNat+4*(right x m).toNat
def digit (z : Nat) :=
  (z.testBit 6).toNat+2*((walk z 1).testBit 6).toNat+4*((walk z 5).testBit 2).toNat

theorem read (h : Armed x m) (g : Top x (siteAt m) z) : value x m=digit z := by
  have a := path h g (by decide : 1≤11)
  have b := path h g (by decide : 5≤11)
  rw [value,left,middle,right,digit]
  rw [show x (siteAt m+6)=z.testBit 6 from g 6,
    show run x 1 (siteAt m+6)=(walk z 1).testBit 6 from a 6,
    show run x 5 (siteAt m+2)=(walk z 5).testBit 2 from b 2]

theorem allThree : high x m ↔ value x m=7 := by
  unfold high value
  cases left x m <;> cases middle x m <;> cases right x m <;> decide

def source (z : Nat) : Nat → Nat
  | 0 => z
  | i+1 => walk (source z i) 11

def measured (z i : Nat) := digit (source z i)

theorem standing (e : ready.testBit (z%65536)=true) (b : ∀j<i,measured z j≠7) (m : Nat) :
    Armed (run (board m z) (11*i)) m ∧
    Top (run (board m z) (11*i)) (siteAt m) (source z i) := by
  induction i with
  | zero => exact ⟨installed m z e,upper _ _⟩
  | succ i ih =>
    obtain ⟨h,g⟩ := ih (fun j a => b j (by omega))
    have f : ¬high (run (board m z) (11*i)) m := by
      rw [allThree,read h g];exact b i (by omega)
    rw [Nat.mul_succ,run_add,source]
    exact ⟨reset h f,path h g (by omega)⟩

theorem record (e : ready.testBit (z%65536)=true) (b : ∀j<i,measured z j≠7) (m : Nat) :
    value (run (board m z) (11*i)) m=measured z i := by
  obtain ⟨h,g⟩ := standing e b m
  exact read h g

theorem observed (e : ready.testBit (z%65536)=true) (b : ∀j<i,measured z j≠7)
    (r : measured z i=7) (m : Nat) :
    Column.initialPair (board m z) (11*i+247+286*m) ∧
    Column.Heartbeat.breaks (board m z) (11*i+248+286*m) := by
  obtain ⟨h,g⟩ := standing e b m
  have f := commit h (allThree.mpr ((read h g).trans r))
  have q : first (board m z) (11*i+249+286*m) := by
    rw [Nat.add_assoc]
    apply f.shift
    intro j u
    have v := (standing (i:=j/11) e (fun k d => b k (by omega)) m).1
    have a := quiet v (t:=j%11) (by omega)
    rwa [←run_add,show 11*(j/11)+j%11=j by omega] at a
  have w := (installed m z e).west
  exact ⟨(Column.time w).mpr (by rwa [show 11*i+247+286*m+2=11*i+249+286*m by omega]),
    Column.Heartbeat.missing w (by rwa [show 11*i+248+286*m+1=11*i+249+286*m by omega])⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide
