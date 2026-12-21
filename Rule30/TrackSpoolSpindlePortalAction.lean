import Rule30.TrackSpoolSpindlePortalLock

/-!
At every eligible physical visit, replace just one control packet
as a causal test. This leaves the high bit intact at the edit and
all timing information intact forever. After one block the high
bit has the complementary value, and the next packet is generated.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

open HeadPilot (q)

variable {x : Tape} {n i r s j m d : Nat} {b : Bool} {y : Row}

theorem resume (x : Tape) (n s d : Nat) :
    Ruler.frame (atVisit x n s) d=live x n (visit s+d) := by
  induction d with
  | zero => rw [Ruler.origin];rfl
  | succ d ih =>
    funext k
    rw [HeadPilot.tick,ih,←Nat.add_assoc,liveStep]

theorem next (x : Tape) (n s d : Nat) :
    Ruler.frame (atVisit x n s) (32*d)=atVisit x n (s+d) := by
  rw [resume,atVisit,show visit s+32*d=visit (s+d) by unfold visit;omega]

theorem Active.locked (g : Active x n i b) (l : visit (s+d)≤date i) :
    Locked (atVisit x n s) (32*d) := by
  intro t a
  rw [resume]
  have z := g.idle (t:=visit s+t) (by unfold visit at *;omega)
  rw [show decide ((visit s+t)%2=0)=decide (t%2=1) by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff];unfold visit;omega] at z
  exact z

theorem Loaded.controls (g : Loaded x n i b r) (l : visit s≤date i)
    (v : value r s=2^j*m) : Controls (atVisit x n s) j m := by
  intro z _ c
  rw [g.seen l _ c,v]

theorem Controls.action (e : Controls y j m) (u : Locked y (32*2^j)) :
    Controls (Ruler.frame y (32*2^j)) j (m+1) ∧
    Controls (Ruler.frame (swap j y) (32*2^j)) j (m+2) ∧
    hi j (Ruler.frame y (32*2^j))=(hi j y ^^ changeAt j y) ∧
    hi j (Ruler.frame (swap j y) (32*2^j))=(!hi j (Ruler.frame y (32*2^j))) := by
  obtain ⟨a,v⟩ := e.run u
  obtain ⟨b,w⟩ := e.flip.run (u.flip j)
  refine ⟨a,b,v,?_⟩
  rw [v,w,changeAt,changeAt,(control j y).1,(control j y).2]
  cases lo j y <;> cases hi j y <;> cases bias j <;> decide

theorem Loaded.cause (g : Loaded x n i b r) (l : visit (s+2^j)≤date i)
    (v : value r s=2^j*m) :
    let y := atVisit x n s
    let trial := Ruler.frame (swap j y) (32*2^j)
    let after := atVisit x n (s+2^j)
    lo j y=decide (m%2=1) ∧ hi j (swap j y)=hi j y ∧
    hi j after=(hi j y ^^ changeAt j y) ∧ hi j trial=(!hi j after) ∧
    Controls after j (m+1) ∧ Controls trial j (m+2) ∧
    ∀t z,q.tap j<z → Ruler.frame (swap j y) t z=live x n (visit s+t) z := by
  have u := g.controls (s:=s) (by have := Nat.two_pow_pos j;unfold visit at *;omega) v
  have h := u.action (g.locked l)
  rw [next] at h
  refine ⟨u.low,(control _ _).2,h.2.2.1,h.2.2.2,h.1,h.2.1,?_⟩
  intro t z a
  rw [←resume]
  exact Ruler.same (a:=q.tap j+1) (fun k c=>support j _ k (by omega)) t z (by omega)


end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
