import Rule30.HiddenTileHollySixteenRun

/-! A variable-width route into a sixteen-state phase. The fixed
23-site spin control has the same western clock even before the
packet has reached a standard codeword. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen
open Ivy.Bud (Stored)
open Rule30.Packet (Has agree)
open Plan.Packed (join)
open Routing.Op (LeftEq)
open Ruler (frame)
open Fir (view)

variable {x y : Row} {n a m b c : Nat}

private theorem clockSafe :
    inspect 0 0 16 23 command 65535 0x194936724f7f77dfddb7b776724ffff89a18d9c93fffee6c21ddde084832320268636724=true := by decide +kernel

theorem body (h : LeftEq x (feed y)) :
    Has (view x (-23)) 0 23 command := by
  intro j l
  rw [view,h _ (by omega),feed,if_neg (by omega)]
  congr 1;omega

theorem lower (g : LeftEq x (feed y)) : LeftEq (slide x) y := by
  have z := Restart.realized (x:=x) (t:=0) (d:=16) (j:= -7) (c:=clock)
    (y:=view y 7) (by
      intro j l;rw [run,g _ (by omega),feed,if_pos (by omega)]) (by
      intro t l r h
      have e := (confirm (Edge.begin (body g)) clockSafe).2 _ l _ h
      rw [frame,Fir.view_run,view] at e
      rw [Nat.zero_add,frame,clock,←e]
      congr 1;omega)
  intro j l
  rw [slide,view,←Nat.zero_add 16,z _ (by omega),view]
  congr 1;omega

theorem transform (g : Stored x (feed y) n a)
    (p : inspect m b 16 (23+n) (join 1 23 command a) 65535 c=true) :
    Stored (slide x) y m b := by
  have h : Has (view x (-23)) (0+↑(23:Nat)) n a := by
    intro j l
    rw [view,show (-23:Int)+(0+↑(23:Nat)+↑j)=0+↑j by omega]
    exact g.word _ l
  have z := (confirm (Edge.begin ((body g.base).append h)) p).1
  refine ⟨lower g.base,?_⟩
  intro j l
  rw [slide,view,z _ l,frame,Fir.view_run,view]
  congr 1;omega

abbrev Route := List (Nat × Nat × Nat)
def checkedPath (i : Nibble) : Nat → Nat → Route → Bool
  | w,z,[] => decide (span i≤w) && agree (span i) z (code i)
  | w,z,(m,b,c)::ds =>
    inspect m b 16 (23+w) (join 1 23 command z) 65535 c &&
    checkedPath i m b ds

theorem orbit_step (x : Row) (t : Nat) : orbit x (t+1)=orbit (slide x) t := by
  funext j
  rw [slide,orbit,orbit,Fir.view_run,←run_add,view,view,view]
  congr 1 <;> omega

theorem route {i : Nibble} {ds : Route} (g : Stored x (build ds.length y) n a)
    (p : checkedPath i n a ds=true) : Ready (orbit x ds.length) y i := by
  induction ds generalizing x n a with
  | nil =>
    rw [checkedPath,Bool.and_eq_true,decide_eq_true_eq] at p
    rw [List.length_nil,origin]
    exact ⟨g.base,g.word.replace p.1 p.2⟩
  | cons d ds ih =>
    obtain ⟨m,b,c⟩ := d
    rw [checkedPath,Bool.and_eq_true] at p
    rw [List.length_cons,orbit_step]
    exact ih (transform g p.1) p.2

end Rule30.HiddenTile.Holly.Home.Sixteen
