import Rule30.HiddenTileHollySixteenClimb

/-! A 23-cell control prefix advances the moving register by one
phase, independent of all cells past its finite eastern edge. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen
open Home.Edge (Prefix pass)
open Ruler (frame)
open Rule30.Packet (Has evolve agree)
open Plan.Packed (join)
open Fir (view)
open Routing.Op (LeftEq)
open Restart (under)

variable {x y : Row} {n a m w : Nat} {i : Nibble}

def inspect (width goal : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,n,a,_,_ => decide (width≤n) && agree width a goal
  | t+1,n,a,m,c =>
    let keep := c &&& 3
    let next := (c >>> 2) &&& 65535
    pass n a m keep next &&
      inspect width goal t (n-2+keep) (Plan.Packed.update 1 a) next (c >>> 18)

theorem confirm {width t c : Nat} (h : Prefix x n a m) (g : inspect width w t n a m c=true) :
    Has (frame x t) 0 width w ∧
    ∀b,b<t → ∀ i : Nat,i<2 → frame x b i=(evolve a b).testBit i := by
  induction t generalizing x n a m c with
  | zero =>
    rw [inspect,Bool.and_eq_true,decide_eq_true_eq] at g
    rw [Ruler.origin]
    exact ⟨h.fixed.replace g.1 g.2,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ t ih =>
    rw [inspect,Bool.and_eq_true] at g
    have e := ih (h.step g.1) g.2
    constructor
    · rw [Nat.add_comm,Ruler.add]
      exact e.1
    intro b l i q
    cases b with
    | zero =>
      have z := (of_decide_eq_true (show decide _=true from g.1)).1
      rw [Ruler.origin,evolve,h.fixed i (by omega),Int.zero_add]
    | succ b =>
      rw [Nat.add_comm b,Ruler.add,Nat.add_comm 1 b,evolve]
      exact e.2 b (by omega) i q

/-- A single circulation step takes 16 ticks and moves seven sites west. -/
def next (i : Nibble) : Nibble := i+1
def command : Nat := 612993
def clock (t : Nat) := evolve command t
def packed (i : Nibble) := join 1 23 command (code i)
def routeBits (i : Nibble) : Nat := [
  0xeeee99918bbbbb1310268636724ffffb9b08777782120c8c839b18ffffb9b18ffffb9b18,
  0xffffb9b087777b2320eeee898189999a0210c4c409a18d9c93fffe268636724b7b776724,
  0x2286367047777b2320eeee99918bbbbb1b18a7a776704777782120084832320268636724,
  0xc4c00981819092666680040021088c0199083333b130066462eeeec4c409a18d9c93dfdd,
  0xffff89a18194906524194906524d9c93dfddf7f76dedd194936724b7b776724f7f77dfdd,
  0xc8c01999a400820010808431310e6c63dfddb7b776724f7f77dfddb7b776724b7b776724,
  0xd9c11dddec8c839b18f7f77dfddb3b3464249999a0210c4c439b18ffffb9b18f7f77dfdd,
  0xb7b776724b7b776724ffff89a18d9c93fffee6c63fffe268636724f7f76dedd194936724,
  0xe6c21dddec8c839b18ffffb9b18ffffb9b18b7b776724f7f76deddd9c93fffe268636724,
  0xc8c839b18ffffb9b18f7f77dfddf7f77dfddf7f77dfddf7f77dfddb7b776724b7b776724,
  0x44c0098081109266043333b2300260626666808431310e6c63fffee6c63fffee6c63dfdd,
  0x77778212088c839b087777b2320268636724f7f76deddd9c93fffee6c21dddec8c839b18,
  0xb7b776724ffff88a18d9c11dddec8c839b18f7f76deddd9c93fffe268606524194936724,
  0xb7b776724f7f77dfddb7b776724b7b776724b7b776724b7b776724b7b776724ffffb9b18,
  0x66669002000843230066462eeee44c439b08777782120084832320e6c63dfddb7b776724,
  0x99892cecd190906424999980210c4c0098189999a0210c4c439b18b7b776724ffffb9b18][i.val]!

set_option maxHeartbeats 80000000
set_option maxRecDepth 5000

theorem checked (i : Nibble) :
    inspect (span (next i)) (code (next i)) 16 (23+span i) (packed i) 65535 (routeBits i)=true := by
  decide +revert +kernel

theorem boundary : ∀i : Nibble,∀u : Fin 16,∀r : Fin 2,
    (evolve (packed i) u.val).testBit r.val=(clock u.val).testBit r.val := by decide +kernel

def feed (y : Row) : Row := fun j =>
  if j< -23 then under clock (-7) 16 (view y 7) j else command.testBit (j+23).toNat

def slide (x : Row) := view (run x 16) (-7)

theorem Ready.body (g : Ready x (feed y) i) :
    Has (view x (-23)) 0 (23+span i) (packed i) := by
  have h : Has (view x (-23)) 0 23 command := by
    intro j l
    rw [view,g.base _ (by omega),feed,if_neg (by omega)]
    congr 1;omega
  apply h.append
  intro j l
  rw [view,show (-23:Int)+(0+↑(23:Nat)+↑j)=0+↑j by omega]
  exact g.word _ l

theorem Ready.spin (g : Ready x (feed y) i) :
    Ready (slide x) y (next i) := by
  obtain ⟨a,b⟩ := confirm (Edge.begin g.body) (checked i)
  constructor
  · have z := Restart.realized (x:=x) (t:=0) (d:=16) (j:= -7) (c:=clock)
      (y:=view y 7) (by
        intro j l;rw [run,g.base _ (by omega),feed,if_pos (by omega)]) (by
        intro t l r h
        have e := b _ l _ h
        rw [frame,Fir.view_run,view,boundary i ⟨t,l⟩ ⟨r,h⟩] at e
        rw [Nat.zero_add,frame,←e]
        congr 1;omega)
    intro j l
    rw [slide,view,←Nat.zero_add 16,z _ (by omega),view]
    congr 1;omega
  intro j l
  rw [slide,view,a _ l,frame,Fir.view_run,view]
  congr 1;omega

end Rule30.HiddenTile.Holly.Home.Sixteen
