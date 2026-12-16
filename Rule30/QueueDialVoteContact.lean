import Rule30.QueueDialVoteTime

/-!
The rightmost vote at d+41 is an actual moving tap. The other
two vote controls are lower cells. Before the flips, the entire
western field through d+533 is the undisturbed medium. The zero
mask will use a reference with an all-time eastern lock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
open Tower.Sentry.Canal
open Tower.Sentry.Canal.Edge (reference source block)
open Latch (translate move)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

def depth (m : Nat) := (-reference.tap (j m)).toNat
def candidate (m : Nat) := 13+(depth m+12)%13
def link (m : Nat) := candidate m+13*((depth m+41-41*candidate m)%2)
def when (m : Nat) := depth m+41-41*link m
def count (m : Nat) := date m+15
def d (m : Nat) := (41:Int)*↑(count m)
def shift (m : Nat) := d m+41*↑(link m)
def rest (m : Nat) := translate (shift m) (run source (when m))
def stage (m : Nat) (v : Bits) := Poll.change (rest m) (d m) v.a v.b v.c
def roof (m : Nat) := shift m+13+↑(when m)

variable (m : Nat) (v : Bits) (l : 127≤m)

theorem range : 13≤link m ∧ link m≤38 := by unfold link candidate;omega

include l
theorem aligned :
    reference.tap (j m)+↑(when m)+shift m=d m+41 ∧
    (8+when m+link m)%13=11 ∧ when m%2=0 := by
  have a : ∀ i:Nat,reference.tap i≤12-↑i := by
    intro i
    induction i with
    | zero => rw [Fast.Clock.tap,show reference.d=12 by rfl];omega
    | succ i ih => have := reference.decrease i;omega
  have b := a (j m)
  have r := range m
  have g := late m l
  unfold shift when link candidate depth at *
  omega

theorem smooth : Lower (rest m) (d m+533) 11 := by
  have a := Corridor.links (block (when m)) (link m-13)
  have z := (aligned m l).2.1
  have q := range m
  intro i
  rw [rest,translate,show d m+533-↑i-shift m=
    0-41*↑(link m-13:Nat)-↑i by unfold shift;omega]
  exact a.phase (u:=11) (by omega) i

theorem actual : Poll.Input (stage m v) (d m) v.a v.b v.c := by
  intro i h
  have b : rest m i=Poll.sea (d m) 11 i := by
    obtain ⟨k,e⟩ : ∃k:Nat,i=d m+533-↑k := ⟨(d m+533-i).toNat,by omega⟩
    rw [e,smooth m l]
    exact (Poll.intact (d m) 11 1 k).symm
  rw [stage,Poll.row,Poll.change,Poll.change,b]

theorem bits :
    (stage m v (d m+24),stage m v (d m+30),stage m v (d m+41))=(!v.a,!v.b,v.c) := by
  have q := actual m v l
  rw [q _ (by omega),q _ (by omega),q _ (by omega),Poll.positions]

omit l in
private theorem applyTrial (x y : Row) (r : Int) (w : Bool)
    (q : y r=w) (e : ∀i,i≠r → x i=y i) : Tower.trial x r w=y := by
  funext i
  by_cases g : i=r
  · rw [g,Tower.trial,if_pos rfl,q]
  rw [Tower.trial,if_neg g,e i g]

theorem setTop (w : Bool) :
    Tower.trial (stage m v) (d m+41) w=stage m {v with c:=w} := by
  apply applyTrial
  · have h := bits m {v with c:=w} l
    simp only [Prod.mk.injEq] at h
    exact h.2.2
  intro i h
  simp only [stage,Poll.change,if_neg h]

theorem setLeft (w : Bool) :
    Tower.trial (stage m v) (d m+24) (!w)=stage m {v with a:=w} := by
  apply applyTrial
  · have h := bits m {v with a:=w} l
    simp only [Prod.mk.injEq] at h
    exact h.1
  intro i h
  simp only [stage,Poll.change,if_neg h]

theorem setMiddle (w : Bool) :
    Tower.trial (stage m v) (d m+30) (!w)=stage m {v with b:=w} := by
  apply applyTrial
  · have h := bits m {v with b:=w} l
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  intro i h
  simp only [stage,Poll.change,if_neg h]

omit l in
theorem upper (i : Int) (h : d m+41<i) : stage m v i=rest m i := by
  rw [stage,Poll.change,if_neg (by omega),if_neg (by omega),if_neg (by omega),Bool.xor_false]

omit l in
theorem even (s : Nat) (q : s%2=0) : Ray.walk 5 s=5 := by
  have g (k : Nat) : Ray.walk 5 (2*k)=5 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,Ray.walk,Ray.walk,ih];rfl
  rw [show s=2*(s/2) by omega]
  exact g _

theorem crest : Fast.Top (stage m v) (roof m) 5 := by
  intro i
  have r := range m
  rw [upper m v _ (by unfold roof shift;omega),rest,translate,
    show roof m+↑i-shift m=13+↑i+↑(when m) by unfold roof;omega,←frame]
  have q : Fast.Top source 13 5 := Tower.Sentry.Canal.Edge.sourceTop.higher 12
  rw [q.run,even _ (aligned m l).2.2]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
