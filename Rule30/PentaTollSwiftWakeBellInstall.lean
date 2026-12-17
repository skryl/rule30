import Rule30.PentaTollSwiftWakeBellRoute

/-!
An arbitrary delay parameter n moves only the two literal input
positions. The full ether is unchanged. Every run is read at sites
−9, −8, −1 and 0. Stage coordinates describe exactly the same
physical rows, translated by the fixed source position and ten ticks.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
open Carrier (ray)
open ZeroReturn.GrowingGate (ether patch)
set_option Elab.async false
set_option maxHeartbeats 1900000

def distance (n : Nat) := 8*(n+3)
def base (n : Nat) := distance n-10
def install (n : Nat) (a b : Bool) := move (patch a b) (distance n)
def atTen (n : Nat) (a b : Bool) := run (install n a b) 10
def handoff (n : Nat) (a b f : Bool) :=
  if f then invert (atTen n a b) (↑(distance n)-2) else atTen n a b

def shot (n : Nat) (a b f : Bool) (t : Nat) :=
  if t<10 then run (install n a b) t else run (handoff n a b f) (t-10)

theorem room (n : Nat) : 24≤distance n ∧ 10≤base n ∧ base n+10=distance n := by
  unfold base distance;omega

theorem literal (n : Nat) (a b : Bool) (i : Int) :
    install n a b i=
      (if i=↑(distance n)+3 then a else if i=↑(distance n)+5 then b else ether i) := by
  simp only [install,move,patch,show (i-↑(distance n)=3)=(i=↑(distance n)+3) by apply propext;omega,
    show (i-↑(distance n)=5)=(i=↑(distance n)+5) by apply propext;omega,
    ether,show (i-↑(distance n))%8=i%8 by unfold distance;omega]

theorem bit (n : Nat) (a b : Bool) :
    run (install n a b) 10 (↑(distance n)-2)=gate a b := by
  have g := tenGate a b
  rw [ray] at g
  rw [install,shift,show (↑(distance n):Int)-2-↑(distance n)=8-↑(10:Nat) by omega,g]

theorem compared (n : Nat) (a b : Bool) :
    handoff n a b true (↑(distance n)-2)≠handoff n a b false (↑(distance n)-2) ∧
    ∀ i : Int,i≠↑(distance n)-2 → handoff n a b true i=handoff n a b false i := by
  have g := single (atTen n a b) (↑(distance n)-2)
  exact ⟨g.1.1,g.2⟩

theorem translated (n : Nat) (a b f : Bool) :
    handoff n a b f=move (stage a b f) (base n) := by
  have w := room n
  have eq (i : Int) : atTen n a b i=ray (patch a b) 10 (i-↑(base n)) := by
    rw [atTen,install,shift,ray,show i-↑(base n)-↑(10:Nat)=i-↑(distance n) by omega]
  funext i
  cases f
  · exact eq i
  simp only [handoff,stage,if_true,move,invert,eq,
    show (i-↑(base n)=8)=(i=↑(distance n)-2) by apply propext;omega]

theorem ordinary (n : Nat) (a b : Bool) (t : Nat) :
    shot n a b false t=run (install n a b) t := by
  rw [shot]
  split
  · rfl
  next l =>
    change run (run (install n a b) 10) (t-10)=_
    rw [←run_add,Nat.add_sub_of_le (by omega)]

theorem after (n : Nat) (a b f : Bool) (u : Nat) :
    shot n a b f (10+u)=run (move (stage a b f) (base n)) u := by
  rw [shot,if_neg (by omega),Nat.add_sub_cancel_left,translated]

theorem physical (n : Nat) (a b f : Bool) (u : Nat) (j : Int) :
    ray (stage a b f) u j=
      shot n a b f (10+u) (↑(distance n)+j-↑(10+u:Nat)) := by
  have g := room n
  rw [after,shift,ray,show (↑(distance n):Int)+j-↑(10+u:Nat)-↑(base n)=j-↑u by omega]

theorem station (n : Nat) (a b f : Bool) (u : Nat) :
    alarm (shot n a b f (10+u)) 0 ↔
      alarm (run (stage a b f) u) (-↑(base n)) := by
  rw [after,moved,Int.zero_sub]

theorem earlier (n : Nat) (a b f : Bool) (t : Nat) (l : t<10) :
    ¬alarm (shot n a b f t) 0 := by
  have z := room n
  rw [shot,if_pos l,install,moved]
  exact calm ((patchWest a b).after t) (by omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
