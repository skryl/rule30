import Rule30.WatchHeadCanalMeterThirteenCycle

/-! Each optional slot reads one cell for occupancy and one
literal or complemented bit for its contents. The first eight
commands advance once per ordinary tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
open Two (Data)
open Compass.Pulse (Word)
open Packet

def slot (occupied value : Bool) : Word := if occupied then [value] else []

/-- The arguments 0 through 18 are the physical sites 1 through 19. -/
def read (f : Fin 19 → Bool) : Nat → Word
  | 0 => [f 5,f 9,f 10]
  | 1 => [f 8,f 7] ++ slot (!f 6) (f 5)
  | 2 => [f 2] ++ slot (f 5) (f 8) ++ slot (!f 9) (f 3)
  | 3 => slot (!f 6) (f 0) ++ slot (f 10) (f 1) ++ [f 0,f 1]
  | 4 => [!f 9] ++ slot (f 7) (f 0) ++ slot (f 9) (f 1) ++ slot (!f 11) (!f 5)
  | 5 => [!f 6] ++ slot (f 6) (f 1) ++ slot (f 12) (f 4)
  | 6 => [!f 5] ++ slot (f 5) (f 13) ++ slot (!f 13) (f 0)
  | 7 => slot (f 14) (f 4) ++ [!f 4]
  | _ => []

def view (x : Row) := read (fun i => x (1+↑i.val))
def fronts (p : Data) : Nat → List Nat
  | 0 => [Two.word p]
  | 1 => Two.frame 1 p
  | t+2 => ((fronts p (t+1)).flatMap (fun z =>
      [Two.image (t+1) z false, Two.image (t+1) z true]))

set_option maxRecDepth 6500
set_option maxHeartbeats 12000000

theorem snapshot (p : Data) :
    ∀i : Fin 8,∀z∈fronts p i.val,read (fun j => z.testBit j.val) i.val=(current p i.val).tape := by
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> decide +kernel

theorem shows {x : Row} {p : Data} {t : Nat} (l : t<8)
    (a : ∃z∈fronts p t,Has x 1 19 z) : view x t=(current p t).tape := by
  obtain ⟨z,e,r⟩ := a
  have h : (fun j : Fin 19 => x (1+↑j.val))=fun j => z.testBit j.val := by
    funext i;exact (r i.val i.isLt).symm
  rw [view,h]
  exact snapshot p ⟨t,l⟩ z e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
