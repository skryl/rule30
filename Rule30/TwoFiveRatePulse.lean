import Rule30.TwoFiveRateGate

/-!
A physical suffix contract. The pulse condition follows the actual
unused controller, so each local advance preserves the all-time
detector specification.
-/
namespace Rule30.Two.Feedback.Five.Rate
open Control Packet Plan.Packed Recurrent Recurrent.Line Routing Routing.Op Wall

def origin (d : Device) (k : Nat) : Int := 6*↑(d.turns+k)
def date (d : Device) (k : Nat) := 13*(d.turns+k)+4

structure Ready (v : Row) (k : Nat) (d : Device) (s : State) : Prop where
  row : ∃ r : Row, d.Live r (Seal.tape (Line.clock k stripe)) s ∧ v=place r (d.turns+k)
  signal : ∀ t, detector.fires (run v t) ↔ t=date d k ∧ d.action s=0

variable {r v : Row} {k : Nat} {d f : Device} {s : State} {b : Bool}

theorem from_live (g : d.Live r (Seal.tape (Line.clock k stripe)) s) (a : d.Clear k) :
    Ready (place r (d.turns+k)) k d s := ⟨⟨r,g,rfl⟩,g.pulse a⟩

theorem Ready.early (h : Ready v k d s) {t : Nat} (l : t≤52) :
    ¬detector.fires (run v t) := by
  intro u
  have p := ((h.signal t).mp u).1
  unfold date Device.turns at p
  omega

theorem Ready.next (h : Ready v k (d.seq f) s) :
    Ready (run v (13*d.cost)) k f (d.action s) := by
  have e : (d.seq f).turns+k=d.cost+(f.turns+k) := by
    unfold Device.turns
    rw [Device.cost_seq]
    omega
  refine ⟨?_,?_⟩
  · obtain ⟨z,q,rfl⟩ := h.row
    refine ⟨_,q.split.2,?_⟩
    funext i
    unfold place frame
    rw [translate,e]
    congr 1
    omega
  intro t
  rw [← run_add,h.signal,date,e,date,Device.apply_seq]
  exact and_congr (by omega) Iff.rfl

theorem Ready.data (h : Ready v k d s) (j : Nat) (l : j<8) :
    v (origin d k+j)=(packet s).testBit j := by
  obtain ⟨r,g,rfl⟩ := h.row
  rw [g.data j l,place,origin]
  congr 1
  omega

def picked (v : Row) (k : Nat) (d : Device) (e : Bool) :=
  if e then toggle (run v 9) (origin d k-1) else run v 9

def launch (b : Bool) (f : Device) := (Device.ask b).seq f

theorem launch_width (b : Bool) (f : Device) : (launch b f).turns=3+f.turns := by
  rw [launch,Device.turns,Device.cost_seq,show (Device.ask b).cost=3 by rfl,Device.turns]
  omega

theorem mount (b : Bool) (f : Device) (k : Nat) (e : Bool) (a : (launch b f).Clear k)
    (c : f.Clear k) :
    let d := launch b f
    let z := d.placed k 2
    let cut := picked z k d e
    run z 9 (origin d k-1)=(!b) ∧
    Ready (run cut 30) k f (supply (b ^^ e)) ∧
    ∀ t<30, ¬detector.fires (run cut t) := by
  let d := launch b f
  let x := d.seed k 2
  have g := Device.start d k 2
  have h : ((Device.ask b).seq f).Live x (Seal.tape (Line.clock k stripe)) 2 := g
  obtain ⟨p,q⟩ := decideY h.split.1 e
  have t : f.Live (onward (strike x e)) (Seal.tape (Line.clock k stripe)) (supply (b ^^ e)) := q
  have w : picked (d.placed k 2) k d e=place (strike x e) (d.turns+k) := by
    funext i
    change picked (place x (d.turns+k)) k d e i=_
    unfold picked strike place origin toggle
    cases e <;> simp only [Bool.false_eq_true,if_false,if_true,translate]
    split <;> split <;> first | rfl | omega
  have u : run (place (strike x e) (d.turns+k)) 30=place (onward (strike x e)) (f.turns+k) := by
    funext i
    unfold place onward
    rw [translate,show d.turns=3+f.turns from launch_width b f]
    congr 1
    omega
  change run (place x (d.turns+k)) 9 (origin d k-1)=_ ∧
    Ready (run (picked (d.placed k 2) k d e) 30) k f _ ∧ _
  rw [w,u]
  refine ⟨?_,from_live t c,?_⟩
  · unfold place origin
    rw [translate,← p]
    congr 1
    omega
  intro i l
  apply a.1.edited g.base (m:=9) (by unfold Device.turns;omega)
  intro j hj
  cases e
  · rfl
  exact if_neg (by omega : j≠ -1)

end Rule30.Two.Feedback.Five.Rate
