import Rule30.PentaTollEastStrikeGridFifoCadencePlaced

/-! One unknown-start causal path. The observer receives the finite
list of raw measurements and the fixed layout constant r. No source
word, width, start tick or queue state is supplied. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Glide
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Probe (fixedBoard)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1400

def monitor (go : Needle.Task) (v : Word) :=
  (List.range v.length).any fun i => marker v i && go (origin i) (offset i) v

def input (r cut k i : Nat) := request r cut k 0 (8+↑i)
def history (r cut k t : Nat) := request r cut k t (Reader.site t)

def configure (r cut k : Nat) (v : Word) : Settings :=
  let w := Bare.unpack Track.Latch.Fixed.P (Bare.restore cut v (input r cut k) (k/r))
  ⟨Track.Latch.Fixed.P,w,8,3670016⟩

def assess (r cut k : Nat) (v : Word) :=
  Bare.present cut v (input r cut k) (k/r) &&
    ((List.range (v.length+1)).any fun h =>
      Bare.present cut v (history r cut k) h &&
      Bare.test (configure r cut k v) (Bare.restore cut v (history r cut k) h))

def read (r : Nat) := monitor (assess r)

def locate (r : Nat) (i : Int) (t : Nat) (b : Bool) : Needle.Task := fun cut k v =>
  let q := request r cut k t i
  decide (q<cut+v.length) && (play v (q-cut)==b)

def bit (r : Nat) (i : Int) (t : Nat) (b : Bool) := monitor (locate r i t b)

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
  (r : Nat) (a : 0<r) (cut : Nat) (l : cut<2^gap p s r)
include a l

theorem understood (go : Needle.Task) (t : Nat)
    (h : monitor go (segment (recording p s r) cut t)=true) :
    go cut (gap p s r) (segment (recording p s r) cut t)=true := by
  simp only [monitor,List.any_eq_true,Bool.and_eq_true] at h
  obtain ⟨i,_,m,g⟩ := h
  obtain ⟨u,e⟩ := identifies (placed p s r a) l t i m
  rwa [e,u] at g

theorem eventual (go : Needle.Task)
    (h : ∃u,∀t,u≤t → go cut (gap p s r) (segment (recording p s r) cut t)=true) :
    ∃u,∀t,u≤t → monitor go (segment (recording p s r) cut t)=true := by
  obtain ⟨u,g⟩ := h
  refine ⟨u+2^(gap p s r+1)+1,?_⟩
  intro t b
  obtain ⟨v,m⟩ := found (placed p s r a) l t (by omega)
  obtain ⟨w,e⟩ := identifies (placed p s r a) l t _ m
  simp only [monitor,List.any_eq_true,Bool.and_eq_true,List.mem_range,segmentLength]
  exact ⟨_,v,m,by rw [w,e];exact g t (by omega)⟩

theorem tape (t : Nat)
    (b : Bare.present cut (segment (recording p s r) cut t) (input r cut (gap p s r))
      (gap p s r/r)=true) :
    configure r cut (gap p s r) (segment (recording p s r) cut t)=settings (fixedBoard p s) := by
  have z (i : Nat) : cut<input r cut (gap p s r) i ∧
      recording p s r (input r cut (gap p s r) i)=(fixedBoard p s).x (8+↑i) :=
    cell p s r a cut l 0 _
  unfold configure
  rw [Bare.restored _ z b,captured p s r a]
  dsimp only [fixedBoard,settings,board]

theorem past (t h : Nat)
    (b : Bare.present cut (segment (recording p s r) cut t) (history r cut (gap p s r)) h=true) :
    Bare.restore cut (segment (recording p s r) cut t) (history r cut (gap p s r)) h=
      clip (Reader.trace (fixedBoard p s).x) h :=
  Bare.restored h (fun i => cell p s r a cut l i (Reader.site i)) b

theorem sound (t : Nat) (b : read r (segment (recording p s r) cut t)=true) :
    Halts (Two.step p) (Two.stopped p) s := by
  have d := understood p s r a cut l (assess r) t b
  rw [assess,Bool.and_eq_true,List.any_eq_true] at d
  obtain ⟨u,h,_,g⟩ := d
  obtain ⟨v,e⟩ := Bool.and_eq_true _ _ |>.mp g
  rw [tape p s r a cut l t u,past p s r a cut l t h v] at e
  exact Bare.positive p s h e

theorem persistent (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃u,∀t,u≤t → read r (segment (recording p s r) cut t)=true := by
  apply eventual p s r a cut l (assess r)
  obtain ⟨q,b⟩ := Bare.possible p s h
  obtain ⟨d,x⟩ := Bare.available cut (recording p s r) (input r cut (gap p s r)) (gap p s r/r)
  obtain ⟨v,z⟩ := Bare.available cut (recording p s r) (history r cut (gap p s r)) q
  refine ⟨q+d+v,?_⟩
  intro t e
  have f := x t (by omega)
  have g := z t (by omega)
  rw [assess,Bool.and_eq_true,List.any_eq_true]
  refine ⟨f,q,List.mem_range.mpr (by rw [segmentLength];omega),?_⟩
  rw [Bool.and_eq_true,tape p s r a cut l t f,past p s r a cut l t q g]
  exact ⟨g,b⟩

theorem detects :
    (∃t,read r (segment (recording p s r) cut t)=true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨t,b⟩
    exact sound p s r a cut l t b
  intro h
  obtain ⟨u,g⟩ := persistent p s r a cut l h
  exact ⟨u,g u (Nat.le_refl _)⟩

theorem spacetime (i : Int) (t : Nat) (b : Bool) :
    (∃u,bit r i t b (segment (recording p s r) cut u)=true) ↔ run (fixedBoard p s).x t i=b := by
  obtain ⟨v,e⟩ := cell p s r a cut l t i
  constructor
  · rintro ⟨u,h⟩
    have y := understood p s r a cut l (locate r i t b) u h
    simp only [locate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,segmentLength] at y
    exact ((segmentAt _ _ _ _ (Nat.le_of_lt v) y.1).trans e).symm.trans y.2
  intro h
  suffices ∃m,∀u,m≤u → bit r i t b (segment (recording p s r) cut u)=true by
    obtain ⟨u,g⟩ := this
    exact ⟨u,g u (Nat.le_refl _)⟩
  apply eventual p s r a cut l (locate r i t b)
  refine ⟨request r cut (gap p s r) t i+1,?_⟩
  intro u y
  simp only [locate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,segmentLength]
  exact ⟨by omega,(segmentAt _ _ _ _ (Nat.le_of_lt v) (by omega)).trans (e.trans h)⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Glide
