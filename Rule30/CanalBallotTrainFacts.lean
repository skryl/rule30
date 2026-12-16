import Rule30.CanalBallotScreen

/-! The same 72-bit prefix returns every 129 ticks at 41 sites west.
Two distinct one-bit vetoes end at the same phase-7 lock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train

def word : Nat := 0x5d966f26a341940adb
def beginBand : Stage := ⟨107,0x32cde4d46832815b6b43a3761b3,[23]⟩
def at100 : Nat := 0xe6d201a59221299a6d738
def at123 : Nat := 0xbc08dc735e29a2e564
def nextBand : Stage := ⟨79,0x6d201a59221299a6d738,[28]⟩

def west100 : Nat := 0x1cda4034b24425334dae713f683f2b4d
def west123 : Nat := 0x17811b8e6bc5345cac8de7ede719c
def earlyEdit : Stage := ⟨120,0xda4034b24425334dac713f683f2b4d,[28]⟩
def lateEdit : Stage := ⟨107,0x11b8e6bc5345cac0de7ede719c,[47]⟩

set_option maxRecDepth 7200
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem packet : Screen.check 85 (· == at100) 100 12 beginBand=true := by
  decide +kernel
theorem copy : Screen.check 72 (· == at123) 23 112 nextBand=true := by
  decide +kernel
theorem returnWord : Screen.check 72 (· == word) 29 112 nextBand=true := by
  decide +kernel
theorem changed : Screen.check 44 (· == 0xde7ede719c) 23 74 earlyEdit=true := by
  decide +kernel
theorem earlyLock : Screen.check 11 (· == 0x1a7) 284 74 earlyEdit=true := by
  decide +kernel
theorem lateLock : Screen.check 11 (· == 0x1a7) 196 97 lateEdit=true := by
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train
