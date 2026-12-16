import Rule30.QueueDialChorusSaved

/-! The actual earlier pair blocks a physical transmitter. A later genuine high crosses the independent wire to the fixed station. No runtime observations enter the rule. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Flag (mark carries)
open Collision (machine root idle q)
set_option maxRecDepth 4096

open QueueVeto.Delivery (Job Stage Passage Ready Stock flight kind wait value response switch)

def collision (x : Row) (t : Job) := frame x (flight t.stage.g)
def out (x : Row) (t : Job) := frame (collision x t) (wait (kind t.stage.g))
def restored (x : Row) (t : Job) :=
  frame (switch (collision x t) t.stage.j (kind t.stage.g)) (wait (kind t.stage.g))

theorem blocked (x : Row) (t : Job) (f : ∀i≥t.stage.j-175,x i=t.stage.plate i) :
    Passage x t.stage.r t.stage.g t.a t.b ∧
    out x t t.stage.j=value t.a t.b ∧ restored x t t.stage.j=value t.a (!t.b) ∧
    response (out x t) t.stage.j (value t.a t.b) ∧
    response (restored x t) t.stage.j (value t.a (!t.b)) := by
  have h : Passage x t.stage.r t.stage.g t.a t.b :=
    t.stage.path.keep (fun i l => f i (by unfold Stage.j;omega))
  have a : Stock (out x t) t.stage.j := by
    intro i l m
    rw [out,collision,←Ruler.add]
    change frame x t.stage.endAt i=_
    rw [Ruler.same f _ _ l,Stage.plate,Copper.plug,Copper.lower _ _ _ _ _ m]
  have b : Ready (collision x t) t.stage.j (kind t.stage.g) t.a t.b := h.meet
  have u : Stock (restored x t) t.stage.j := by
    intro i l m
    exact (b.retained _ (Nat.le_refl _) _ m).trans (a i l m)
  exact ⟨h,b.output,b.swapped.output,a.result _ b.output,u.result _ b.swapped.output⟩

variable (w : Word) (d : Nat)
def priorRow := (clock w d).row (stamp w (early w d))
def swap := (line w d).edit

theorem trueLoss (p : true∈w) :
    let x := priorRow w d
    let t := prior w d
    Passage x t.stage.r t.stage.g true true ∧
    out x t t.stage.j=true ∧ restored x t t.stage.j=false ∧
    response (out x t) t.stage.j true ∧ response (restored x t) t.stage.j false :=
  blocked _ (prior w d) (plate p d)

theorem before (i : Int) :
    run (row w d) (moment w d) ((line w d).point (moment w d) i)=priorRow w d i :=
  (line w d).moving _ _

theorem ordered (p : w≠[]) : moment w d<launch w d := by
  have u := Binary.earlier (loaded w d) rfl (infinite p (late w d))
    (show early w d<late w d by have := indices w d;omega)
  exact Nat.mul_lt_mul_of_pos_left u Collision.positive

theorem genuine (p : w≠[]) :
    let c := clock w d
    let t := stamp w (late w d)
    let s := line w d
    (∃v : Word,Binary.parse c q.width (c.row t) (late w d) (seen w::v)=true) ∧
    s.point (launch w d) (c.tap (late w d+1))=tip w d ∧
    c.row t (c.tap (late w d+1))=seen w ∧
    (∀i<s.wire.span,run (row w d) (launch w d+i) (tip w d-↑i)=seen w) ∧
    ∀m j v,¬Binary.parse c m s.changed j (seen w::v)=true := by
  obtain ⟨v,h,e⟩ := front w d p
  have z := (advance w d p (late w d)).2.1
  rw [h] at z
  let s := line w d
  have a := current w d p
  refine ⟨⟨v,z⟩,s.aimed,s.genuine.trans a,?_,s.excluded e⟩
  rw [row,s.assembled a]
  exact s.wire.path _

theorem verdict (p : w≠[]) :
    let has := ∃i,carries (now w i).tape
    (Watched.alarm.eventually (row w d) ↔ has) ∧
    (Failed (run (row w d)) 0 ↔ has) ∧
    ((∃t,hit (swap w d t) 0) ↔ ¬has) := by
  dsimp only
  rw [marked p,first w d p,row,swap,(line w d).trial (current w d p),
    (line w d).assembled (current w d p),Collision.Wire.heartbeat,seen,decide_eq_true_eq]
  let h := (line w d).wire
  by_cases f : true∈w
  · rw [decide_eq_true f]
    exact ⟨Iff.rfl,Iff.rfl,iff_of_false (fun ⟨t,k⟩ => h.lost t k) (fun k => k f)⟩
  rw [decide_eq_false f]
  exact ⟨Iff.rfl,Iff.rfl,iff_of_true ⟨_,h.gained.1⟩ f⟩

theorem alarm (p : true∈w) :
    First (row w d) 0 (report w d) ∧ Broken (run (row w d)) 0 (report w d+1) ∧
    ∀t,¬hit (swap w d t) 0 := by
  have a := current w d (List.ne_nil_of_mem p)
  rw [seen,decide_eq_true p] at a
  rw [row,swap,(line w d).assembled a,(line w d).trial a]
  exact ⟨(line w d).wire.active.1,(line w d).wire.active.2,(line w d).wire.lost⟩

theorem silent (p : w≠[]) (n : true∉w) :
    (∀t,¬hit (run (row w d) t) 0) ∧ hit (swap w d (report w d)) 0 := by
  have a := current w d p
  rw [seen,decide_eq_false n] at a
  rw [row,swap,(line w d).assembled a,(line w d).trial a]
  exact ⟨(line w d).wire.quiet,(line w d).wire.gained.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
