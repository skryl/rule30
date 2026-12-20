import Rule30.GridRevisitPulse23RestartCheck

/-!
Restart the 23-trit register from the first trit of any incoming profile. The receiver emits one pulse exactly when both incoming bits are low. The same 26-trit preamble works on every branch.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Restart

def startIndex : Carry → Nat
  | cold => 0
  | warm => 62
  | hot => 203

def initial : Family := [cold,warm,hot].flatMap fun q =>
  (slot groups (startIndex q)).members.map (q :: ·)

private theorem closed : initial.all (fun s =>
    (initial.contains (cross s false)) && (initial.contains (cross s true)))=true := by
  decide +kernel

theorem seed (x : Tape) (n : Nat) : trace x n 6 ∈ initial := by
  induction n with
  | zero => rw [Profile.begin];decide +kernel
  | succ n ih =>
    have t := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp closed _ ih)
    rw [one]
    cases x n
    · exact List.contains_iff_mem.mp t.1
    · exact List.contains_iff_mem.mp t.2

theorem first (x : Tape) (n : Nat) :
    Held x n [state x n] (slot groups (startIndex (state x n))).members := by
  obtain ⟨q,_,r⟩ := List.mem_flatMap.mp (seed x n)
  obtain ⟨s,a,e⟩ := List.mem_map.mp r
  rw [trace] at e
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  exact ⟨_,a,by unfold At;rw [List.length_append,size];rfl⟩

def core : Nat := 0x2ab0f21e98bf855e2aa1563d37a61d49eccd9fefb7
def charge := digits "21202002121212121212121212"
def leading (q : Carry) := if q=cold then charge++clock else charge

private theorem route (q : Carry) :
    verifies groups 0 167 core [q] (startIndex q) (leading q) 56=true := by
  cases q <;> decide +kernel

private theorem endSet : (slot groups 56).members.all (fun r =>
    [mark 0,mark 1,mark 2].contains (r.take 3))=true := by decide +kernel

variable {x : Tape} {n : Nat}

theorem receiver (w : Window x n 167 core.testBit) :
    ∃m, At x (n+167) (leading (state x n)++mark m) := by
  obtain ⟨s,h,g⟩ := drive checked w (by decide : 0+167≤167) (first x n) (route _)
  have e := List.contains_iff_mem.mp (List.all_eq_true.mp endSet s h)
  have b : ∃m, s.take 3=mark m := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  obtain ⟨m,p⟩ := b
  refine ⟨m,?_⟩
  obtain ⟨l,r⟩ := g.take
  rw [←p]
  apply l.extend
  exact At.take (b:=s.drop 3) (by rwa [List.take_append_drop]) |>.1

end Restart

end Rule30.Grid.Revisit.Pulse23
