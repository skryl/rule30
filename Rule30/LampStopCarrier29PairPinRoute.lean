import Rule30.LampStopCarrier29PairBoard
import Rule30.LampStopCarrier29PairPinRun

/-! Single-site intervention, repeated marker reuse and all later commands on one orbit. -/
namespace Rule30.LampStop.Carrier29.Pair
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Pin
variable {x : Row} {n m t p : Nat} {a : Job} {b : Bool} {v : List Op}

theorem untouched (d : Stack x m p v) (h : n+143<m) :
    Stack (Quad.Pulse.Beat.Toggle.Meet.force x (n+143) b) m p v := by
  induction v generalizing m p with
  | nil => trivial
  | cons o v ih =>
    obtain ⟨g,f⟩ := d
    refine ⟨?_,ih f (by omega)⟩
    intro j l
    rw [Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega),g _ l]

theorem handoff (l : 2≤n) (h : Arrival x n p t) (s : Stack x n p (a.code++v)) :
    frame x t (-↑(n+143:Nat))=(!a.bit) ∧ frame x (t+94) (-↑(n+143:Nat))=a.bit ∧
    Signal (flip (frame x t) n a.bit) (n+328) 96 136 (some (!a.bit)) ∧
    Stack (flip (frame x t) n a.bit) (n+328) 96 (List.replicate a.weight .use++([.release]++v)) := by
  have u := period (quiet s h.prior) (u:=0) h.aligned
  rw [Job.code,List.cons_append,List.append_assoc] at u
  obtain ⟨g,d⟩ := u
  have f := (pass (transmit (o:=.load a.bit) (b:=false) l h.active g)).1
  have z := literal l h.active g
  rw [Ruler.add]
  exact ⟨z.1,z.2,opposite l h.active g,
    untouched (n:=n) (quiet d (t:=94) (fun r j => f r (by change r<230;omega))) (by
      change n+143<n+328;omega)⟩

def trial (w : List Bool) (u : List Job) (a : Job) (v : List Job) :=
  flip (frame (row w (u++a::v)) (time w u)) (cut w u) a.bit

theorem value (w : List Bool) (u v : List Job) (a : Job) :
    let y := row w (u++a::v)
    frame y (time w u) (-↑(cut w u+143:Nat))=(!a.bit) ∧
    frame y (time w u+94) (-↑(cut w u+143:Nat))=a.bit := by
  obtain ⟨h,d⟩ := Pair.result w u (a::v)
  rw [slots] at d
  have r := handoff (by unfold cut port;omega) h d
  exact ⟨r.1,r.2.1⟩

theorem altered (w : List Bool) (u v : List Job) (a : Job) (r : Nat) (l : r≤a.weight) :
    Signal (trial w u a v) (cut w u+328+481*r) (96+4*r)
      (136+344*r+29*(r*(!a.bit).toNat)) (some (!a.bit)) := by
  obtain ⟨h,d⟩ := Pair.result w u (a::v)
  rw [slots] at d
  obtain ⟨_,_,s,f⟩ := handoff (by unfold cut port;omega) h d
  rw [←Nat.add_sub_of_le l,Pair.replicate,List.append_assoc] at f
  exact (loop r s (by omega) f).1

theorem downstream (w : List Bool) (u v z : List Job) (a : Job) :
    Arrival (trial w u a (v++z)) (cut w u+a.span+span v) (94+a.shift+shift v)
      (280+344*a.weight+29*(a.weight*(!a.bit).toNat)+delay v+29*gain v) ∧
    Stack (trial w u a (v++z)) (cut w u+a.span+span v) (94+a.shift+shift v) (slots z) := by
  obtain ⟨h,d⟩ := Pair.result w u (a::(v++z))
  rw [slots,Pair.append] at d
  obtain ⟨_,_,s,f⟩ := handoff (by unfold cut port;omega) h d
  obtain ⟨r,g,z⟩ := loop a.weight s (by omega) f
  have e := execute v (release r (by omega) g) (by omega) z
  unfold Job.span Job.shift
  rw [show cut w u+(527+481*a.weight)=cut w u+328+481*a.weight+199 by omega,
      show 94+(3+4*a.weight)=96+4*a.weight+1 by omega,
      show 280+344*a.weight+29*(a.weight*(!a.bit).toNat)=
        136+344*a.weight+29*(a.weight*(!a.bit).toNat)+144 by omega]
  exact e

end Pin
end Rule30.LampStop.Carrier29.Pair
