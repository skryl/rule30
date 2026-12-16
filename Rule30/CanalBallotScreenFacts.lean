import Rule30.CanalBallotScreen

/-! Small kernel certificates. Each check recomputes the intermediate
sets of words, including both continuations at each transition. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen
set_option maxRecDepth 7000
set_option maxHeartbeats 11000000
set_option Elab.async false

def initial : Nat := 0x17825883f2e863e6e22f16
def first : Nat := 0x5e1ee713f683f2b4d
def second : Nat := 0x8ac8de7ede719c
def shared : Nat := 0x1fb415bdee6

def before : Stage := ⟨79,0x25883f2e863e6e22f16,[47]⟩
def left : Stage := ⟨61,0x1ee713f683f2b4d,[47]⟩
def right : Stage := ⟨50,0x2c8de7ede719c,[34]⟩
def entrance : Stage := ⟨38,0x3b415bdee6,[7]⟩
def short : Stage := ⟨37,0x1b415bdee6,[15]⟩

theorem load : check 67 (· == first) 63 11 before=true := by decide +kernel
theorem write : check 56 (· == second) 23 74 left=true := by decide +kernel
theorem settle : check 44 (· == shared) 34 97 right=true := by decide +kernel
theorem emit : check 16 (· == 0xadb) 101 131 entrance=true := by decide +kernel
theorem report : check 1 (· == 1) 101 131 short=true := by decide +kernel
theorem move : check 16 (· == 0xadb) 129 12 start=true := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen
