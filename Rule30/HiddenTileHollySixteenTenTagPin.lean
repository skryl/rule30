import Rule30.HiddenTileHollySixteenTenTagCycle

/-! A single physical change during the final landing is equivalent
to using another 23-site prefix one tick earlier. The prefix is
a proof device. The causal intervention changes just one cell. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Pin
open Fir (view)
open Routing.Op (LeftEq)
open Ivy.Bud (Stored)
open Ruler (frame)
open Rule30.Packet (Has evolve)
open Plan.Packed (join)

def replacement : Nat := 3291777
def flip (x : Row) (p : Int) : Row := fun j => if j=p then !x j else x j
def change (x : Row) : Row := fun j =>
  if -23≤j ∧ j<0 then replacement.testBit (j+23).toNat else x j
def side (a : Nat) (b : Bool) : Row := fun j =>
  if j=0 then b else a.testBit (j+23).toNat

variable {x y : Row} {j : Int} {n a m b c : Nat}

private theorem shared (g : LeftEq x (feed y)) (l : j< -10 ∨ -1≤j) : change x j=x j := by
  rw [change]
  split
  · rename_i h
    rw [g _ h.2,feed,if_neg (by omega)]
    have e : ∀u : Fin 23,u.val<13 ∨ 22≤u.val →
        replacement.testBit u.val=command.testBit u.val := by decide +kernel
    exact e ⟨(j+23).toNat,by omega⟩ (by dsimp;omega)
  rfl

private theorem table : ∀d : Bool,∀r : Fin 12,
    Rule30.step (side replacement d) (↑r.val-12)=
      flip (Rule30.step (side command d)) (-1) (↑r.val-12) := by decide +kernel

theorem single (g : LeftEq x (feed y)) : run (change x) 1=flip (run x 1) (-1) := by
  funext z
  change Rule30.step (change x) z=flip (Rule30.step x) (-1) z
  by_cases l : z< -12 ∨ 0≤z
  · rw [flip,if_neg (by omega),Rule30.step,Rule30.step,shared g (by omega),shared g (by omega),
      shared g (by omega)]
  have p (t : Int) (u : -23≤t) (v : t≤0) : side command (x 0) t=x t := by
    rw [side]
    split
    · congr 1;omega
    rw [g _ (by omega),feed,if_neg (by omega)]
  have q (t : Int) (u : -23≤t) (v : t≤0) : side replacement (x 0) t=change x t := by
    rw [side,change]
    split
    · rw [if_neg (by omega)];congr 1;omega
    rw [if_pos (by omega)]
  have h := table (x 0) ⟨(z+12).toNat,by omega⟩
  dsimp only at h
  rw [show (↑(z+12).toNat:Int)-12=z by omega,flip,Rule30.step,Rule30.step,
    q _ (by omega) (by omega),q _ (by omega) (by omega),q _ (by omega) (by omega),
    p _ (by omega) (by omega),p _ (by omega) (by omega),p _ (by omega) (by omega)] at h
  exact h

theorem transform (g : Stored x (feed y) n a)
    (p : inspect m b 16 (23+n) (join 1 23 replacement a) 65535 c=true)
    (q : ∀u : Fin 16,∀r : Fin 2,
      (evolve (join 1 23 replacement a) u.val).testBit r.val=(Sixteen.clock u.val).testBit r.val) :
    Stored (slide (change x)) y m b := by
  have h : Has (view (change x) (-23)) 0 (23+n) (join 1 23 replacement a) := by
    have e : Has (view (change x) (-23)) 0 23 replacement := by
      intro j l
      rw [view,change,if_pos (by omega)];congr 1;omega
    apply e.append
    intro j l
    rw [view,show (-23:Int)+(0+↑(23:Nat)+↑j)=0+↑j by omega,change,if_neg (by omega)]
    exact g.word _ l
  obtain ⟨u,v⟩ := confirm (Edge.begin h) p
  constructor
  · have z := Restart.realized (x:=change x) (t:=0) (d:=16) (j:= -7) (c:=Sixteen.clock)
      (y:=view y 7) (by
        intro j l;rw [run,change,if_neg (by omega),g.base _ (by omega),feed,if_pos (by omega)]) (by
        intro t l r a
        have e := v _ l _ a
        rw [frame,Fir.view_run,view,q ⟨t,l⟩ ⟨r,a⟩] at e
        rw [Nat.zero_add,frame,←e]
        congr 1;omega)
    intro j l
    rw [slide,view,←Nat.zero_add 16,z _ (by omega),view]
    congr 1;omega
  intro j l
  rw [slide,view,u _ l,frame,Fir.view_run,view]
  congr 1;omega

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Pin
