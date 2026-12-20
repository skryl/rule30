import Rule30.LampStopShuttleSwitchPort

/-!
There are three sites where an internal trit can be changed. The
choice depends on the arriving phase and the current letter only.
After toggling the generated bit the two apertures together report
the output of the other letter. A payload may move between the two
apertures. Their concatenated, trimmed tape is the source observable.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch
set_option Elab.async false
set_option maxHeartbeats 2600000

def index (p b : Bool) : Nat := if p==b then if b then 8 else 14 else 0
def driver (p b : Bool) : Fin 3 := if p||b then 0 else 1
def pre (p b : Bool) := (entry b).take (index p b)
def post (p b : Bool) := (entry b).drop (index p b+2)
def reach (p b : Bool) := 216*(index p b+2)
def wait (p b : Bool) := 216*index p b+218
def cell (p b : Bool) (n : Nat) := origin ((post p b).length+n)+116
def seen (p b : Bool) (k : Nat) :=
  if k<index p b+2 then usual p b k
  else trit.execute (stateBit b) ((post p b).take (k-(index p b+2)))

theorem divide (p b : Bool) :
    entry b=pre p b++(driver p b::0::post p b) := by cases p <;> cases b <;> rfl

theorem firstLength (p b : Bool) : (pre p b).length=index p b := by
  cases p <;> cases b <;> rfl

theorem lastLength (p b : Bool) : index p b+2+(post p b).length=16 := by
  cases p <;> cases b <;> rfl

theorem primer (p b : Bool) :
    Primer (driver p b) (trit.execute (stateBit p) (pre p b)) b := by
  cases p <;> cases b
  · exact ba
  · exact aa false
  · exact aa true
  · exact aa false

theorem finalize (p b : Bool) :
    trit.execute (stateBit b) (post p b)=stateBit (following p (!b)) := by
  cases p <;> cases b <;> decide +kernel

theorem sameTape (p b : Bool) :
    issue (seen p b 7) ++ issue (seen p b 15)=give p (!b) := by
  cases p <;> cases b <;> decide +kernel

def patch (x : Row) (t : Nat) (j : Int) (r : Nat) :=
  if r<t then run x r else run (flip (run x t) j) (r-t)

def revise (x : Row) (p b : Bool) (n : Nat) := patch x (wait p b) (cell p b n)

theorem patchShift (x : Row) (t : Nat) (j : Int) (k : Nat) :
    shift (patch x (k+t) j) k=patch (run x k) t j := by
  funext i
  simp only [shift,patch,Nat.add_lt_add_iff_left,Nat.add_sub_add_left,run_add x k i,run_add x k t]

theorem patchAfter (x : Row) (t : Nat) (j : Int) (k : Nat) (l : t≤k) :
    shift (patch x t j) k=run (patch x t j k) := by
  funext i
  rw [shift,patch,patch,if_neg (by omega),if_neg (by omega),←run_add,show k+i-t=k-t+i by omega]

theorem patchOnly (x : Row) (t : Nat) (j i : Int) :
    patch x t j t i≠run x t i ↔ i=j := by
  rw [patch,if_neg (by omega),Nat.sub_self,run,flip]
  by_cases h : i=j <;> simp [h]

theorem patchAlarm (x : Row) (t : Nat) (j : Int) (h : 215<j) (k : Nat) (l : k≤t+214) :
    pulse.fires (patch x t j k) ↔ pulse.fires (run x k) := by
  rw [patch]
  split
  · rfl
  have d (i : Fin pulse.pattern.length) :
      run (flip (run x t) j) (k-t) (-6+↑i.val)=run x k (-6+↑i.val) := by
    have : i.val<8 := i.isLt
    rw [unchanged _ _ _ _ (by omega),←run_add,Nat.add_sub_of_le (by omega)]
  exact ⟨fun a i => (d i).symm.trans (a i),fun a i => (d i).trans (a i)⟩

end Rule30.LampStop.Shuttle.Switch
