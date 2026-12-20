import Rule30.LampStopBorrowToggleRun

/-!
One extra 24-cell record permits an actual reset. It consumes either
incoming pressure with the same western input, erases the old value
at tick 48 and launches the selected new value. The other commands
continue using the original hold and toggle paths.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

structure Cmd where
  reset : Bool
  data : Bool
  deriving DecidableEq, Repr

def Cmd.apply (c : Cmd) (s : Bool) := (s && !c.reset) ^^ c.data
def Cmd.launch (c : Cmd) := c.reset || c.data

def erased : Word := ⟨0xabc6c8,0xeeeeeee3e3f8⟩

def part (c : Cmd) (s : Bool) (i : Fin 4) : Word :=
  if c.reset then
    match i.val with
    | 0 => pulse true s 0
    | 1 => erased
    | 2 => pulse false c.data 2
    | _ => initial c.data
  else pulse c.data s i

theorem erase_valid : erased.Valid := Verify.valid (m:=3) (by decide +kernel)

theorem erase_link : Link (pulse true false 0) (pulse true true 0) erased erased :=
  Pair.link (by decide +kernel)

theorem legalPart (c : Cmd) (s : Bool) (i : Fin 4) : (part c s i).Valid := by
  rw [part]
  split
  · split
    · exact valid _ _ _
    · exact erase_valid
    · exact valid _ _ _
    exact valid _ _ _
  exact valid _ _ _

theorem start (c : Cmd) (s : Bool) : part c s 0=pulse c.launch s 0 := by
  rcases c with ⟨_|_,d⟩ <;> rfl

theorem finish (c : Cmd) (s : Bool) :
    (part c s 3).code=(initial (c.apply s)).code := by
  rcases c with ⟨_|_,d⟩ <;> cases d <;> cases s <;> rfl

theorem output (c : Cmd) (s : Bool) : (part c s 3).bits.testBit 4=c.apply s := by
  rcases c with ⟨_|_,d⟩ <;> cases d <;> cases s <;> rfl

theorem inner (c : Cmd) (s : Bool) (i : Fin 4) (l : i.val<3) :
    Link (part c false i) (part c s i)
         (part c false (i+1)) (part c s (i+1)) := by
  rcases c with ⟨_|_,d⟩
  · exact Toggle.inner _ _ _ l
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · cases s
    · exact identical rfl
    exact erase_link
  · exact identical rfl
  exact identical rfl

end Rule30.LampStop.Borrow.Toggle.Write
