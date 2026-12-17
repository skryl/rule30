import Rule30.PentaTollEastStrikeGridFifoCadenceSeven

/-! A finite idle address table and a two-tick high on the very
same receiver. The table uses only the repeating western stock.
A full cone of highs would be low one return later. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Sync
open Routing.Op (LeftEq)
open Two.Feedback.Five (packet)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1200

variable {x y : Row}

def shared (x y : Row) := ∀k,LeftEq (run x (3670016*k)) y

theorem common (h : initial gate x) (g : initial gate y) : shared x y := by
  intro k j l
  have a := (runs h (7*k)).base j l
  have b : supply gate (7*k)=supply gate 0 := by
    cases k with
    | zero => rfl
    | succ k =>
      have v : Controller.Repeats gate 0 (7*(k+1)) :=
        ⟨by omega,fun i _ => by rw [gate,gate,show (i+7*(k+1))%7=i%7 by omega]⟩
      have w := controller.shared v
      rw [Nat.zero_add] at w
      exact w
  rw [b,show 524288*(7*k)=3670016*k by omega] at a
  exact a.trans (g.base j l).symm

theorem shield (h : shared x y) (k d : Nat) (f : d<3670016) (j : Int) (l : j≤-3670016) :
    run x (3670016*k+d) j=run y d j := by
  rw [run_add]
  apply light_cone
  intro i _ b
  exact h k i (by omega)

theorem gone (n : Nat) (j : Int) : run (fun _ => true) (n+1) j=false := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [run,Rule30.step,ih,ih,ih]
    rfl

theorem low (h : shared y y) (d : Nat) (l : d<3670016) :
    ∃r : Nat,r<7340033 ∧ run y d (-3670016-r)=false := by
  apply Classical.byContradiction
  intro no
  have a (j : Int) (e : -11010048≤j) (f : j≤-3670016) : run y d j=true := by
    cases z : run y d j with
    | true => rfl
    | false =>
      exact False.elim (no ⟨(-3670016-j).toNat,by omega,by
        rwa [show -3670016-↑(-3670016-j).toNat=j by omega]⟩)
  have b : run (run y d) 3670016 (-7340032)=run (fun _ => true) 3670016 (-7340032) :=
    light_cone (fun j i z => a j (by omega) (by omega))
  have c := shield h 1 d l (-7340032) (by decide)
  rw [←run_add,Nat.add_comm] at b
  rw [Nat.mul_one] at c
  exact (by decide : true≠false) ((a (-7340032) (by decide) (by decide)).symm.trans
    (c.symm.trans (b.trans (gone 3670015 _))))

def zeroAt (y : Row) (d : Nat) : Int :=
  -3670016-↑(((List.range 7340033).find? fun r : Nat => !(run y d (-3670016-r))).getD 0)

theorem found (h : shared y y) (d : Nat) (l : d<3670016) :
    zeroAt y d≤-3670016 ∧ run y d (zeroAt y d)=false := by
  obtain ⟨r,e,f⟩ := low h d l
  let p := fun r : Nat => !(run y d (-3670016-r))
  have b : ((List.range 7340033).find? p).isSome :=
    List.find?_isSome.mpr ⟨r,List.mem_range.mpr e,by simp [p,f]⟩
  obtain ⟨j,z⟩ := Option.isSome_iff_exists.mp b
  have a := List.find?_some z
  unfold zeroAt
  rw [z]
  exact ⟨by omega,by simpa [p] using a⟩

def stock := (install gate 0 7).row []
def table (y : Row) : Vector Int 3670016 := Vector.ofFn fun r => zeroAt y r.val
def idle (t : Nat) := (table stock)[t%3670016]'(Nat.mod_lt _ (by decide))

theorem lookupIdle (t : Nat) : idle t=zeroAt stock (t%3670016) := by
  simp only [idle,table,Vector.getElem_ofFn]

theorem quiet (h : initial gate x) (t : Nat) : run x t (idle t)=false := by
  have g : initial gate stock := seed fixed []
  have e := Nat.mod_lt t (show 0<3670016 by decide)
  obtain ⟨l,b⟩ := found (common g g) _ e
  have a := shield (common h g) (t/3670016) _ e _ l
  rw [Nat.div_add_mod] at a
  rw [lookupIdle,a,b]

theorem pair (h : initial gate x) (k : Nat) :
    run x (524288*k) 1=true ∧ run x (524288*k+1) 1=true := by
  have b : ∀i : StrikePort.Digit, (packet (Bell.packet i)).testBit 0=false ∧
    (packet (Bell.packet i)).testBit 1=true := by decide +kernel
  have a : run x (524288*k) 0=false := (Stem.sample (runs h k) 0 (by decide)).trans (b _).1
  have c : run x (524288*k) 1=true := (Stem.sample (runs h k) 1 (by decide)).trans (b _).2
  refine ⟨c,?_⟩
  rw [run,Rule30.step,show (1:Int)-1=0 by decide,a,c,localRule]
  rfl

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Sync
