import Rule30.QuickStopTripwireReplay

/-! The initial row, three generated data sites and one later
control site. These extra settings belong only to diagnostic runs. -/
namespace Rule30.Quick.Stop.Free.Tripwire

abbrev Data := Bool × Bool × Bool
def key : Data := (true,false,false)
def origin := 0x308378285e20a432328e
def delivered := east origin 7
def contents (z : Nat) : Data := (z.testBit 223,z.testBit 219,z.testBit 218)

def set (z i : Nat) (b : Bool) :=
  if z.testBit i=b then z else z ^^^ 2^i

def insert (z : Nat) (w : Data) :=
  set (set (set z 223 w.1) 219 w.2.1) 218 w.2.2

def incoming (w : Data) := insert delivered w
def switch (w : Data) := east (incoming w) 25
def force (w : Data) (b : Bool) := set (switch w) 62 b
def laps (b : Bool) := if b then 10 else 14
def rewrite (b : Bool) := if b then 924 else 1012
def signal (b : Bool) := if b then 978 else 1066

set_option maxRecDepth 22000
set_option maxHeartbeats 39000000
set_option Elab.async false

theorem deliveredCheck :
    origin%2^31=0x2432328e ∧ check 7 origin=true ∧
    delivered%2^31=0x2432328e ∧ contents delivered=key := by
  decide +kernel

theorem switchCheck (w : Data) :
    incoming w%2^31=0x2432328e ∧ check 25 (incoming w)=true ∧
    switch w%2^31=0x2432328e ∧ (switch w).testBit 62=decide (w=key) := by
  rcases w with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem forceCheck (w : Data) (b : Bool) :
    force w b%2^31=0x2432328e ∧ check (laps b) (force w b)=true ∧
    drive (east (force w b) (laps b))=.ten := by
  rcases w with ⟨c,d,e⟩
  cases c <;> cases d <;> cases e <;> cases b <;> decide +kernel

end Rule30.Quick.Stop.Free.Tripwire
