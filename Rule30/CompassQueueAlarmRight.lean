import Rule30.CompassQueueAlarmEdge

/-!
Simultaneous coverage of all right-hand sites. Put i=6+u. The four
samples for a trial n are taken starting at physical time u+n in the
vertical case and u+n+3 in the horizontal case. The age of the compiled
input adds one common phase shift to all four. A witness is allowed to
depend on the site, orientation and target word.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Alarm
open Plan.Packed (ones)
open Pulse (Word)

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

/-- 43 distinct relevant starting phases. The single all-zero five-bit
prefix is used with a sixth one to ensure nontermination. -/
def catalog := (words 1 ++ words 2 ++ words 3 ++ words 5 ++
  [[false,false,false,false,false,true]]).filter (fun w => decide (true ∈ w))

def trial (v : Bool) (u n : Nat) := u + n + if v then 0 else 3

def query (v : Bool) (n r : Nat) :=
  roll (n + if v then r else 3) (col (n+3 - if v then 3-r else r))

def traces (v : Bool) (p : Nat) :=
  anyMask (fun n => mask period p (query v n) 4) 47

def across (x : Nat) : List Word → Nat
  | [] => 0
  | w::ws => roll (64*(body w+1)+1) x ||| across x ws

def checkAll (v : Bool) (p : Nat) := across (traces v p) catalog

-- Keep the large kernel checks sequential.
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private theorem horizontal0 : ∀ q : Fin 4, checkAll false (0+q.val)=ones period :=
  by decide +kernel
private theorem horizontal4 : ∀ q : Fin 4, checkAll false (4+q.val)=ones period :=
  by decide +kernel
private theorem horizontal8 : ∀ q : Fin 4, checkAll false (8+q.val)=ones period :=
  by decide +kernel
private theorem horizontal12 : ∀ q : Fin 4, checkAll false (12+q.val)=ones period :=
  by decide +kernel
private theorem vertical0 : ∀ q : Fin 4, checkAll true (0+q.val)=ones period :=
  by decide +kernel
private theorem vertical4 : ∀ q : Fin 4, checkAll true (4+q.val)=ones period :=
  by decide +kernel
private theorem vertical8 : ∀ q : Fin 4, checkAll true (8+q.val)=ones period :=
  by decide +kernel
private theorem vertical12 : ∀ q : Fin 4, checkAll true (12+q.val)=ones period :=
  by decide +kernel

theorem complete (v : Bool) (p : Nat) (hp : p<16) : checkAll v p = ones period := by
  by_cases a : p<4
  · rw [show p=0+↑(⟨p,a⟩ : Fin 4) by simp]
    cases v
    · exact horizontal0 _
    · exact vertical0 _
  by_cases b : p<8
  · let q : Fin 4 := ⟨p-4,by omega⟩
    rw [show p=4+q.val by unfold q; simp; omega]
    cases v
    · exact horizontal4 _
    · exact vertical4 _
  by_cases c : p<12
  · let q : Fin 4 := ⟨p-8,by omega⟩
    rw [show p=8+q.val by unfold q; simp; omega]
    cases v
    · exact horizontal8 _
    · exact vertical8 _
  let q : Fin 4 := ⟨p-12,by omega⟩
  rw [show p=12+q.val by unfold q; simp; omega]
  cases v
  · exact horizontal12 _
  · exact vertical12 _

end Rule30.Rotor.Front.Pair.Compass.Queue.Alarm
