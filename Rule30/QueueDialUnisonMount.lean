import Rule30.QueueDialUnisonPlate

/-! Build only the old record and its physical clock. Attach
one input-free receiver template below the entire moving
computation. No later payload is given to the assembler. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Collision (machine input now late price strobe tail q Wire sample)
set_option maxRecDepth 4096

def blank (t u : Nat) : Wire where
  x _ := false
  hi := 0
  clear _ _ := rfl
  nonneg := Int.le_refl _
  time := t
  span := t+1
  pos := by omega
  extra := u

namespace Rate
variable (r : Rate) (n : Nat) (b : Bool) (u : Nat)
def scaled : Copper.Dart.Ray where
  x := (Collision.stage n b).x
  period := r.scale*(Collision.stage n b).period
  flip := Copper.Fuse.oddChange (Collision.stage n b).flip r.odd

def delay := r.scale*Collision.test n b
def initial := Collision.calibrated (r.scaled n b) (r.delay n b)
def moved := frame (r.initial n b) (r.gap n b)

theorem length :
    (r.scaled n b).period=r.stride*2^(late n+1) := by
  change r.scale*(Collision.stage n b).period=_
  rw [Collision.speed,Collision.tickSize,←Nat.mul_assoc,Nat.mul_comm r.scale,stride]

theorem dated : r.gap n b=r.delay n b+r.stride*(age (late n) (b::tail n b)-7*2^late n) := by
  have k : r.gap n b=r.scale*Collision.gap n b := by
    rw [gap,stride,Collision.gap,Collision.tickSize,Nat.mul_comm 512, Nat.mul_assoc]
    rfl
  rw [k,(Collision.timeOrder n b).2,Nat.mul_add,Collision.tickSize,←Nat.mul_assoc r.scale 512,
    Nat.mul_comm r.scale 512];rfl

theorem result : r.moved n b 0=b := by
  rw [moved,r.dated]
  exact Collision.readHead _ _ _ _ (r.length n b) _ _

theorem aligned (i : Int) (l : 0<i) :
    r.initial n b i=Collision.bankRow n b i := by
  rw [initial,Collision.upper _ _ _ l,Collision.bankRow,Collision.upper _ _ _ l];rfl

theorem crown : Edge.Finite (r.initial n b) ∧
    ∀i>Collision.height n b+↑q.width,r.initial n b i=false := by
  have g (i : Int) (l : Collision.height n b+↑q.width<i) : r.initial n b i=false := by
    have := Collision.elevated n b
    rw [r.aligned n b _ (by omega),Collision.top n b _ (by omega)]
    exact q.north _ (by omega)
  exact ⟨⟨_,g⟩,g⟩

theorem empty (t : Nat) (i : Int) (l : Collision.height n b+↑q.width<i) :
    frame (r.initial n b) t i=false := by
  induction t generalizing i with
  | zero => rw [Ruler.origin];exact (r.crown n b).2 _ l
  | succ t ih =>
    rw [HiddenTile.advance,ih _ l,ih _ (by omega),ih _ (by omega)]
    rfl

def cable : Wire where
  x := r.moved n b
  hi := Collision.height n b+↑q.width
  clear i l := r.empty n b _ i l
  nonneg := by have := Collision.elevated n b;omega
  time := r.launch n b
  span := r.launch n b+1
  pos := by omega
  extra := u

def origin := (r.cable n b u).home
def oldSite := r.origin n b u+↑(r.loss b)
def source := Copper.place (r.initial n b) (-r.oldSite n b u)
def bound := Collision.height n b+↑q.width+r.oldSite n b u
def core := Edge.rewind (r.source n b u) (r.bound n b u) (r.loss b)
def template := blank (r.launch n b) u
def seed := Copper.stitch (r.core n b u)
    (fun i => (r.template n b u).board false (i+↑(r.launch n b)))
    (r.origin n b u) (r.launch n b)

theorem high (i : Int) (l : r.bound n b u<i) : r.source n b u i=false := by
  unfold bound at l
  exact (r.crown n b).2 _ (by change _< -r.oldSite n b u+i;omega)

theorem finite : Edge.Finite (r.seed n b u) := by
  have e := (Edge.restored (r.high n b u) (r.loss b)).2 0 (Nat.zero_le _)
  refine ⟨max (r.origin n b u) (r.bound n b u-↑(r.loss b)),?_⟩
  intro i l
  rw [seed,Copper.upper _ _ _ _ _ (by omega)]
  exact e _ (by omega)

theorem old (i : Int) (l : r.origin n b u≤i) :
    frame (r.seed n b u) (r.loss b) i=r.initial n b (i-r.origin n b u) := by
  rw [seed,Ruler.same (Copper.upper _ _ _ _) _ _ l,frame,core,
    (Edge.restored (r.high n b u) (r.loss b)).1,source,Copper.place,
    show -r.oldSite n b u+(i+↑(r.loss b))=i-r.origin n b u by unfold oldSite;omega]

theorem surface (i : Int) (l : r.origin n b u≤i) :
    frame (r.seed n b u) (r.launch n b) i=r.moved n b (i-r.origin n b u) := by
  have f (j : Int) (g : r.origin n b u≤j) :
      frame (r.seed n b u) (r.loss b) j=
        Copper.place (r.initial n b) (-r.origin n b u) j := by
    rw [r.old _ _ _ _ g,Copper.place,show -r.origin n b u+j=j-r.origin n b u by omega]
  rw [←r.order,Ruler.add,Ruler.same f _ _ l,Copper.Atlas.shiftFrame,
    show -r.origin n b u+i=i-r.origin n b u by omega]
  rfl

theorem assembled : r.seed n b u=(r.cable n b u).seed b := by
  let s := r.cable n b u
  let w := r.template n b u
  have m : Matched w s := ⟨rfl,rfl,rfl⟩
  apply Edge.unique (r.finite n b u) (s.finite b) (t:=r.launch n b)
  funext j
  let i := j-↑(r.launch n b)
  have h : i+↑(r.launch n b)=j := Int.sub_add_cancel _ _
  have t : s.tip=r.origin n b u+↑(r.launch n b) := Int.sub_add_cancel _ _ |>.symm
  by_cases l : i<r.origin n b u
  · have g : j<w.tip := by rw [m.joint.1,t];omega
    have e := m.sameWest false b _ g
    rw [w.installed] at e
    change _=run (s.seed b) s.time j
    rw [←e]
    have y := Copper.lower (r.core n b u)
      (fun k => w.board false (k+↑(r.launch n b))) (r.origin n b u) (r.launch n b) i l
    dsimp only at y
    rw [frame,h] at y
    exact y
  have z := r.surface n b u i (by omega)
  rw [frame,h] at z
  change _=run (s.seed b) s.time j
  rw [z,s.installed,Wire.board,Copper.place,show -s.tip+j=i-r.origin n b u by omega]
  by_cases k : i=r.origin n b u
  · rw [k,Int.sub_self,r.result,Wire.line,if_pos rfl]
  exact (s.east b _ (by omega)).symm

end Rate
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
