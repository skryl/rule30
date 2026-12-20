import Rule30.LampStopQuintBridge

/-!
All physical words for one three-card instruction. Each row of five
words is ordered by incoming state. The last card writes exactly the
canonical word of the new state.
-/
namespace Rule30.LampStop.Quint
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 100000000

def initial : State → Word :=
  pick ⟨0x3a62,0xcc0ce⟩ ⟨0x1262,0xee0ce⟩ ⟨0x3662,0xf80ce⟩ ⟨0x1062,0x330ce⟩ ⟨0x2262,0x3e0ce⟩

def first : Act → State → Word
  | .hold => pick ⟨0x1742,0xfb3ee⟩ ⟨0x0d42,0xb33ee⟩ ⟨0x2242,0xee3ee⟩ ⟨0x1a42,0xec3ee⟩ ⟨0x3942,0xc33ee⟩
  | .p => pick ⟨0x0418,0xeecf8⟩ ⟨0x1a18,0xcccf8⟩ ⟨0x3818,0x3f8f8⟩ ⟨0x0818,0xef8f8⟩ ⟨0x2e18,0x30cf8⟩
  | .q => pick ⟨0x16fd,0xcc3bb⟩ ⟨0x0cfd,0x3fbbb⟩ ⟨0x23fd,0x033bb⟩ ⟨0x1bfd,0xcfbbb⟩ ⟨0x38fd,0x3bbbb⟩

def second : Act → State → Word
  | .hold => pick ⟨0x0d39,0xbbecf⟩ ⟨0x3739,0xe3ecf⟩ ⟨0x0239,0xeeecf⟩ ⟨0x3439,0x0cecf⟩ ⟨0x0739,0x33ecf⟩
  | .p => pick ⟨0x0e3d,0xb833b⟩ ⟨0x143d,0xbb33b⟩ ⟨0x213d,0x3333b⟩ ⟨0x113d,0xe333b⟩ ⟨0x283d,0xfe33b⟩
  | .q => pick ⟨0x1539,0xbbecf⟩ ⟨0x1739,0xe3ecf⟩ ⟨0x2839,0xb8ecf⟩ ⟨0x0739,0x33ecf⟩ ⟨0x0a39,0xeeecf⟩

theorem valid (s : State) : Good (initial s) := by
  exact Verify.valid (w:=initial s) ((by decide +kernel :
    ∀i : State, Verify.verify (initial i)=true) s)

theorem first_valid (a : Act) (s : State) : Good (first a s) := by
  have z : ∀i : State, Verify.verify (first a i)=true := by cases a <;> decide +kernel
  exact Verify.valid (z s)

theorem second_valid (a : Act) (s : State) : Good (second a s) := by
  have z : ∀i : State, Verify.verify (second a i)=true := by cases a <;> decide +kernel
  exact Verify.valid (z s)

theorem first_link (a : Act) (s : State) :
    Link (initial 0) (initial s) (first a 0) (first a s) := by
  have q : ∀i : State, Bridge.agrees (initial 0) (initial i) (first a 0) (first a i)=true := by
    cases a <;> decide +kernel
  exact Bridge.link (q s)

theorem second_link (a : Act) (s : State) :
    Link (first a 0) (first a s) (second a 0) (second a s) := by
  have q : ∀i : State, Bridge.agrees (first a 0) (first a i) (second a 0) (second a i)=true := by
    cases a <;> decide +kernel
  exact Bridge.link (q s)

theorem third_link (a : Act) (s : State) :
    Link (second a 0) (second a s) (initial (a.apply 0)) (initial (a.apply s)) := by
  have q : ∀i : State, Bridge.agrees (second a 0) (second a i) (initial (a.apply 0)) (initial (a.apply i))=true := by
    cases a <;> decide +kernel
  exact Bridge.link (q s)

end Rule30.LampStop.Quint
