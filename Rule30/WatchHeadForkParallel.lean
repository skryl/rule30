import Rule30.WatchHeadForkFeedback

/-! Two arbitrarily large counts can drain concurrently on
one orbit. The first zero decision controls the size of the second.
The second can be completely read while the older count is still
being released. Only the first test at each cut enters a fresh stage. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

def Signal (x : Row) (j : Int) (t n : Nat) :=
  ∀ r≤n, frame x (t+15*r+1) (j+3)=decide (r=n) ∧
    frame x (t+15*r+5) (j-3)=(decide (r%2=1) || !(decide (r=n))) ∧
    frame x (t+15*r+6) (j-5)=(!(decide (r%2=1)) && !(decide (r=n)))

variable {x : Row} {j : Int} {q : Bool} {a : Stage} {as : Script} {us : Program}

theorem Running.signal (h : Running x j q (a::as) us) (g : a.valid q) :
    Signal x (a.exit j) a.time (a.due q) := by
  intro r l
  obtain ⟨_,u,_,e,b⟩ := h.residue g r l
  rw [show a.exit j-3=a.start j-7 by unfold Stage.exit;omega,
    show a.exit j-5=a.start j-9 by unfold Stage.exit;omega]
  exact ⟨u.raw,e,b⟩

theorem Signal.shift {m t n : Nat} (h : Signal (frame x m) j t n) :
    Signal x j (m+t) n := by
  intro r l
  simpa only [←add,←Nat.add_assoc] using h r l

theorem Running.paired (m : Nat) (u : Job)
    (h : Running x j q (a::amplify m u::as) us) (g : a.valid q) :
    let b := amplify m u
    let v := u.act (a.result q)
    let s := a.time+1+b.time
    let i := b.exit (a.exit j)
    Signal x (a.exit j) a.time (a.due q) ∧
    Signal x i s (if v then 0 else m+1) ∧
    Running (frame x (s+1)) i v as us := by
  have f := amplifier m u (a.result q)
  have e := h.next g
  have r := (e.signal f.1).shift
  have t := e.next f.1
  rw [f.2.1] at r
  rw [←add,←Nat.add_assoc,f.2.2] at t
  exact ⟨h.signal g,r,t⟩

theorem Running.divert (m : Nat) (u : Job)
    (h : Running x j q (a::amplify m u::as) us) (g : a.valid q) (v : Bool) :
    let b := amplify m u
    let y := alter (frame x (a.time+1)) (a.exit j) v
    let i := b.exit (a.exit j)
    Signal y i b.time (if u.act v then 0 else m+1) ∧
    Running (frame y (b.time+1)) i (u.act v) as us := by
  have e : Running (alter (frame x (a.time+1)) (a.exit j) v) (a.exit j) v
      (amplify m u::as) us := Entry.replace (h.next g) v
  have f := amplifier m u v
  have r := e.signal f.1
  have t := e.next f.1
  rw [f.2.1] at r
  rw [f.2.2] at t
  exact ⟨r,t⟩

def both (d : Bool) : Job := ⟨8,d⟩

theorem both_act (d q : Bool) : (both d).act q=(q && d) := by
  cases d <;> cases q <;> decide +kernel

theorem overlap (n k : Nat) (l : k≤n) (m : Nat) (d : Bool)
    (h : Running x j false (compareAt n k l::amplify m (both d)::as) us) :
    let a := compareAt n k l
    let b := amplify m (both d)
    let i := b.exit (a.exit j)
    let t := a.time+1+b.time
    let v := decide (k=0) && d
    Signal x (a.exit j) a.time k ∧
    Signal x i t (if v then 0 else m+1) ∧
    Running (frame x (t+1)) i v as us ∧
    (46+92*m≤k → t+15*(m+1)+6<a.time+15*k+1) := by
  have c := comparison n k l
  have e := h.paired m (both d) c.1
  dsimp only at e ⊢
  rw [c.2.1,c.2.2.1,both_act] at e
  refine ⟨e.1,e.2.1,e.2.2,?_⟩
  dsimp only [Stage.time,amplify,HeadGauge.ticksAt]
  omega

end Rule30.HeadFork
