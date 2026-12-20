import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeSwitch

/-!
Reprogram the third register cell in place as a causal test.
In accumulation mode a changed bit remains changed on every
subsequent tick, not only at the polling times. In comparison
mode it is overwritten. The two lower digits and the selector
are unchanged for both trials.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
set_option maxRecDepth 6300
set_option maxHeartbeats 2400000

variable {x y : Row} {s t k : Nat} {b u q : Bool} {i : Int}

theorem later (a : Carrier.Agree i (ray y s) (ray x t)) (k : Nat) :
    Carrier.Agree i (ray y (s+k)) (ray x (t+k)) := by
  rw [Carrier.add,Carrier.add]
  exact a.after k

theorem At.steady (h : At x t false u q)
    (a : Carrier.Agree 1719 (ray y s) (ray x (t+4008))) :
    stored y (s+3)=(stored y s ^^ (q || u)) := by
  have c : Rhythm y s := by
    intro j i l
    rw [later a j _ (by omega)]
    exact (h.clock.later (k:=4008) (by decide)) j i l
  have f := (check false u q).2.2.2 rfl
  have p : Known (ray y s) (body false u q) := by
    intro i r
    have g := f.1
    rw [a _ (by omega)]
    exact h.clock.run h.data 4008 i r
  have z := p.extend
  rw [f.1,show (15:Int)+↑(1705:Nat)=1720 by decide] at z
  obtain ⟨l,d⟩ := f.2 (stored y s)
  exact ((c.run z 3) 1705 l).symm.trans d

theorem At.repeated (h : At x t false u q)
    (a : Carrier.Agree 1719 (ray y s) (ray x (t+4008))) (k : Nat) :
    (stored y (s+3*k) ^^ stored x (t+4008+3*k))=(stored y s ^^ stored x (t+4008)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨r,d,p⟩ := h.visit k
    have e := later a (3*k)
    rw [show t+4008+3*k=t+3*k+4008 by omega] at e
    have g := p.steady e
    have z := p.physical.2.2.2.2 rfl
    rw [show t+3*k+4008=t+4008+3*k by omega] at z
    rw [show s+3*(k+1)=s+3*k+3 by omega,
      show t+4008+3*(k+1)=t+4008+3*k+3 by omega,g,z,←ih]
    exact (by decide : ∀a b c:Bool, ((a ^^ c) ^^ (b ^^ c))=(a ^^ b)) _ _ _

theorem At.retained (h : At x t false u q)
    (a : Carrier.Agree 1719 (ray y s) (ray x (t+4008))) (k : Nat) :
    stored y (s+k)=stored x (t+4008+k) ↔ stored y s=stored x (t+4008) := by
  have f (j : Nat) (z : stored y (s+j)=stored x (t+4008+j)) :
      ∀i,j≤i → stored y (s+i)=stored x (t+4008+i) := by
    have r : Carrier.Agree 1720 (ray y (s+j)) (ray x (t+4008+j)) := by
      intro i l
      by_cases d : i=1720
      · subst i;exact z
      exact later a j i (by omega)
    intro i l
    have q := later r (i-j) 1720 (by decide)
    rw [show s+j+(i-j)=s+i by omega,show t+4008+j+(i-j)=t+4008+i by omega] at q
    exact q
  constructor
  · intro z
    have p := h.repeated a k
    rw [f k z (3*k) (by omega),Bool.xor_self] at p
    exact (by decide : ∀a b:Bool,false=(a ^^ b) → a=b) _ _ p
  exact fun z=>f 0 z k (by omega)

theorem belowEdit (x : Row) (s : Nat) (v : Bool) (k : Nat) :
    Carrier.Agree 1719 (ray (alter x s 1720 v) k) (ray x (s+k)) := by
  have a : Carrier.Agree 1719 (ray (alter x s 1720 v) 0) (ray x s) :=
    fun i l=>(sites x s 1720 v).2 i (by omega)
  simpa only [Nat.zero_add] using later a k

theorem support (x : Row) (s : Nat) (p : Int) (v : Bool) :
    Guard.trial x s p v p=v ∧ (∀i,i≠p → Guard.trial x s p v i=Rule30.run x s i) :=
  ⟨if_pos rfl,fun _ a=>if_neg a⟩

theorem At.persistent (h : At x t false u q) (v : Bool) (k : Nat) :
    let s := t+4008
    let p : Int := 1720-↑s
    let y := Guard.trial x s p v
    y p=v ∧ (∀i,i≠p → y i=Rule30.run x s i) ∧
    (Rule30.run y k (p-↑k)=Rule30.run x (s+k) (p-↑k) ↔ v=stored x s) := by
  have z := h.retained (s:=0) (belowEdit x (t+4008) v 0) k
  rw [Nat.zero_add,stored,stored,stored,(sites x (t+4008) 1720 v).1,location] at z
  dsimp only
  rw [show (1720:Int)-↑(t+4008:Nat)-↑k=1720-↑(t+4008+k:Nat) by omega]
  exact ⟨(support _ _ _ _).1,(support _ _ _ _).2,z⟩

theorem At.erased (h : At x t true u q) (v : Bool) (k : Nat) :
    let s := t+4008
    let p : Int := 1720-↑s
    let y := Guard.trial x s p v
    Rule30.run y (4008+k) (p-↑(4008+k:Nat))=
      Rule30.run x (s+4008+k) (p-↑(4008+k:Nat)) := by
  let s := t+4008
  let y := alter x s 1720 v
  have a : At x s true u q := h.cycle 334
  have b : At y 0 true u q := by
    refine ⟨a.clock.edit (by decide) v,?_⟩
    intro i l
    have j : (core true u q).1=115 := by cases q<;>rfl
    rw [show y=alter x s 1720 v from rfl,(sites x s 1720 v).2 _ (by omega)]
    exact a.data i l
  have d : Carrier.Agree 1720 (ray y 4008) (ray x (s+4008)) := by
    intro i l
    by_cases z : i=1720
    · subst i
      exact (b.response.2.1 rfl).trans (a.response.2.1 rfl).symm
    exact belowEdit x s v 4008 i (by omega)
  have z := later d k 1720 (by decide)
  rw [show y=alter x s 1720 v from rfl,location,ray] at z
  dsimp only
  rw [show (1720:Int)-↑(t+4008:Nat)-↑(4008+k:Nat)=1720-↑(t+4008+(4008+k):Nat) by omega]
  rw [Nat.add_assoc s 4008 k] at z
  rw [Nat.add_assoc (t+4008) 4008 k]
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
