import Rule30.GridRevisitPhaseDelayCharge

/-!
The signed processor and the independent table share one initial
row. The adaptation rail has fixed width. Its installation uses
only the number of source instructions.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Charge
open HiddenFollow.Phase hiding total
open HiddenTile.Fir (view view_run)
open Tally (Job init total contact ray)
open Bridge (Arrival)
open Unary (Program Ahead)
open Ruler (frame)
open Scan (Launched Mark)
open Seek (Bits)

def prep (v : Program) (n : Nat) :=
  place (view (Jump.install (fun _ => false) v) (-anchor n)) (ray (85*n)) (35+90*(85*n)) rail
def source (a b c : Bool) (u : List Job) (v : Program) :=
  Tally.load (prep v u.length) a b c (code u)
def system (a b c : Bool) (u : List Job) (v : Program) :=
  view (source a b c u v) (anchor u.length)

variable {x y : Row} {w : Program} {j : Int} {t p : Nat} {s : State}
variable {a b c : Bool} {u : List Job}

theorem align (h : Arrival x j p s t) : Arrival (view x j) 0 p s t := by
  refine ⟨fun i l => ?_,fun i l => ?_,h.2.2⟩
  · obtain ⟨q,g,e⟩ := h.1 i l
    refine ⟨q,fun b r => ?_,e⟩
    rw [Tap.plane,view,Int.zero_add]
    exact g b r
  rw [Tap.plane,view,Int.zero_add]
  exact h.2.1 i l

theorem below (h : Ahead x 0 18 w) (e : ∀i,i<0 → y i=x i) : Ahead y 0 18 w := by
  constructor
  · intro i l
    rw [e _ (by omega)]
    exact h.1 i l
  intro n
  constructor
  · intro i l
    rw [e _ (by omega)]
    exact (h.2 n).1 i l
  intro i l
  rw [e _ (by omega)]
  exact (h.2 n).2 i l

theorem west (a b c : Bool) (u : List Job) (v : Program) (i : Int) (l : i<0) :
    system a b c u v i=Jump.install (fun _ => false) v i := by
  have e : anchor u.length+i<ray (code u).length := by
    rw [(counts true u).1]
    unfold anchor
    omega
  rw [system,view,source,Tally.west _ _ _ _ _ _ e,prep,
    untouched _ _ _ _ _ (.inl (by rw [strand.1];unfold anchor;omega)),view,
    show -anchor u.length+(anchor u.length+i)=i by omega]

theorem east (a b c : Bool) (u : List Job) (v : Program) (i : Int) (l : 44-anchor u.length≤i) :
    system a b c u v i=false := by
  rw [system,view,source,Tally.east _ _ _ _ _ _ (by omega)]

theorem entry (a b c : Bool) (u : List Job) (v : Program) :
    Arrival (source a b c u v) (ray (85*u.length)) (35+90*(85*u.length)) .low
      (contact (init a b c) (code u)) := by
  have e := Tally.delivered (prep v u.length) a b c (code u)
  rw [(counts true u).1] at e
  exact e

theorem staged (a b c : Bool) (u : List Job) (v : Program) :
    Cold (source a b c u v) (ray (85*u.length)) (35+90*(85*u.length)) rail := by
  refine (cold (view (Jump.install (fun _ => false) v) (-anchor u.length)) _ _ _).congr (fun i l => ?_)
  rw [source,Tally.west _ _ _ _ _ _ (by rw [(counts true u).1];exact l)]
  rfl

theorem launch (a b c : Bool) (u : List Job) (v : Program) :
    Launched (system a b c u v) 0 (key (init a b c) u) v := by
  have e := (entry a b c u v).go (staged a b c u v)
  rw [strand.1,strand.2.1,strand.2.2.1,timing] at e
  have g := align e
  refine ⟨below (Jump.ahead _ _) (west a b c u v),fun i l => ?_,g.2.1,?_⟩
  · exact (g.1 i l).rephase (by omega)
  have := g.2.2
  omega

theorem dispatch (a b c : Bool) (u : List Job) (d : Bits) (op : Program) :
    let x := system a b c u (Jump.table d op)
    let k := key (init a b c) u
    let t := time k
    (∀i,i<t → ∀e,¬Mark (run x i) (-175) e) ∧
    (∀e,Mark (run x t) (-175) e ↔ e=d k) ∧
    (∀n,run x (t+7484*n) (-175-2482*↑n)=d (k+n) ∧
      run x (t+7484*n+3742) (-1416-2482*↑n)=(op (k+n)).apply (d (k+n))) := by
  have h := launch a b c u (Jump.table d op)
  have l := (index (init a b c) u).1
  have w := h.marked
  rw [Jump.entry _ _ _ l] at w
  exact ⟨w.1,w.2,Jump.stream h l⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Charge
