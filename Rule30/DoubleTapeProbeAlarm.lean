import Rule30.DoubleTapeProbeClock

/-! The fixed window observes a branch on every ordinary Rule 30
tick. The level-two alarm fires exactly one turn after a true sample.
Neither endpoint of the window depends on the number of turns. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
open Ruler Receiver.Wave.Dispatch
open Rule30.Plan.Packed (pack pack_lt pack_bit)
set_option Elab.async false

variable {x : Row} {q p : Bool} {t : Nat}

theorem Drive.early (d : Drive x) (le : t≤100) : Present x t := by
  intro j lo hi
  rw [shield.high _ _ _ lo,←Nat.zero_add t,←phase,Nat.zero_add]
  exact light_cone (fun _ _ _ => d.pre _ (by omega))

theorem Drive.present (d : Drive x) (h : Mode x (state q)) (le : t≤303) : Present x t := by
  by_cases lt : t≤93
  · exact d.early (by omega)
  have u (b : Bool) : 303<lag b+10*(rounds b-1) ∧
      -399≤ -406+(place b:Int)-9*↑(rounds b-1:Nat)+2 := by decide +revert +kernel
  obtain ⟨a,e⟩ := u (sample x)
  have small := (params (sample x)).1
  intro j lo hi
  have v := ((d.first h).1.right (rounds (sample x)-1)).2
    (t-lag (sample x)) (by omega) j (by omega)
  rwa [←Ruler.add,show lag (sample x)+(t-lag (sample x))=t by omega,
    ←shield.high _ _ _ lo] at v

private theorem signature (u : Fin 101) :
    (∀ j : Fin 7, bit (-311+j.val+11*u.val)=bit (-311+j.val+u.val)) → u.val=0 := by
  decide +revert +kernel

theorem gap (a : Present x t) (le : t≤303) (b : Drive (run x t)) : t%101=0 := by
  apply signature ⟨t%101,by omega⟩
  intro i
  have v := a (-406+i.val) (by omega) (by omega)
  rw [frame,b _ (by omega) (by omega),if_pos (by omega),stock,stock] at v
  dsimp only
  exact (bit.same (j:=95+(-406+i.val)+11*t) (by omega)).trans
    (v.symm.trans (bit.same (by omega)))

private def legs (b : Bool) (t : Nat) := (t-lag b)/10
private def prior (b : Bool) (t : Nat) := lag b+10*legs b t
private def len (b : Bool) (t : Nat) := t+place b-378-9*legs b t
private def pre (b : Bool) (t : Nat) :=
  pack (fun i => stock (prior b t) (-28-↑t+i)) (len b t) ||| (17 <<< len b t)

private theorem regular (p : Bool) (u : Fin 3) :
    let t := 101*(u.val+1)
    let n := len p t
    let z := pre p t
    let a := t-prior p t
    prior p t+a=t ∧
    -406+(place p:Int)-9*legs p t= -28-↑t+↑n ∧
    ((a=8 ∧ n=10 ∧ z=18087) ∨
      (8≤Quick.clear z (n+5) a ∧ (evolve z a).testBit 7=false)) := by
  decide +revert +kernel

theorem Drive.offset (d : Drive x) (h : Mode x (state q)) (u : Fin 3)
    (et : t=101*(u.val+1)) : ¬Drive (run x t) := by
  have data := regular (sample x) u
  rw [←et] at data
  obtain ⟨finish,whereAt,cond⟩ := data
  have a := ((d.first h).1.right (legs (sample x) t)).1
  rw [←Ruler.add,whereAt] at a
  let j : Int := -28-↑t
  let n := len (sample x) t
  let z := Probe.pre (sample x) t
  let v := prior (sample x) t
  have y : Fits (frame x v) j (n+5) z := by
    have low : Fits (frame (shield x) v) j n
        (pack (fun i => stock v (j+i)) n) := by
      intro i hi
      rw [pack_bit,decide_eq_true hi,Bool.true_and]
      exact a.early _ (by unfold j n at *;omega)
    have high := low.join a.2.1.1 (pack_lt _ _)
    intro i hi
    rw [shield.high _ _ _ (by unfold j;omega)]
    exact high i hi
  intro bad
  rcases cond with ⟨e,f,g⟩|⟨l,w⟩
  · change t-v=8 at e
    change n=10 at f
    change z=18087 at g
    rw [f,g] at y
    have full := overlap_short y
    rw [←Ruler.add,show v+8=t by unfold v at *;omega] at full
    have r := full 6 (by decide)
    rw [frame,show j+↑(6:Nat)+↑t= -22 by unfold j;omega,
      bad _ (by decide) (by decide)] at r
    exact Bool.noConfusion (show true=false from r)
  have r := (Quick.reveal y (t-v) 7 l).trans w
  rw [←Ruler.add,show v+(t-v)=t from finish,frame,
    show j+↑(7:Nat)+↑t= -21 by unfold j;omega,bad _ (by decide) (by decide)] at r
  exact Bool.noConfusion (show true=false from r)

theorem quiet (d : Drive x) (h : Mode x (state q)) (next : Drive (run x 404))
    (pos : 0<t) (lt : t<404) : ¬Drive (run x t) := by
  intro e
  by_cases early : t≤303
  · have a := gap (d.present h early) early e
    let u : Fin 3 := ⟨t/101-1,by omega⟩
    exact d.offset h u (by dsimp [u];omega) e
  rw [show 404=t+(404-t) by omega,run_add] at next
  have v := gap (e.early (t:=404-t) (by omega)) (by omega) next
  omega

theorem Here.clock (h : Here x q) (t : Nat) :
    Drive (run x t) ↔ ∃ i, t=404*i := by
  constructor
  · intro d
    by_cases eq : t%404=0
    · exact ⟨t/404,by omega⟩
    have a := h.advance (t/404)
    apply False.elim
    apply quiet a.drive a.2 a.next.drive (t:=t%404) (by omega) (by omega)
    rwa [←run_add,show 404*(t/404)+t%404=t by omega]
  rintro ⟨i,rfl⟩
  exact (h.advance i).drive

def mark (p : Bool) : Row := fun i =>
  if i< -2 then
    if i< -21 then stock 0 i else code.testBit (i+21).toNat
  else (raw (state p)).testBit (i+2).toNat

private def window (p : Bool) (n : Nat) : Detector :=
  ⟨-406,List.ofFn (fun i : Fin (404+n) => mark p (-406+i.val)),by simp⟩
def alarm (p : Bool) := window p 10

private theorem window_hit (n : Nat) :
    (window p n).fires x ↔ Drive x ∧ Fits x (-2) n (raw (state p)) := by
  constructor
  · intro f
    have eq (j : Int) (lo : -406≤j) (hi : j< -2+↑n) : x j=mark p j := by
      have v := f ⟨(j+406).toNat,by simp [window];omega⟩
      simp only [window,List.get_eq_getElem,List.getElem_ofFn] at v
      rwa [show (-406:Int)+↑(j+406).toNat=j by omega] at v
    constructor
    · intro i lo hi
      rw [eq i lo (by omega),mark,if_pos hi]
    intro i hi
    rw [eq _ (by omega) (by omega),mark,if_neg (by omega),show (-2+↑i+2:Int).toNat=i by omega]
  rintro ⟨d,w⟩ j
  have v := j.isLt
  simp only [window,List.length_ofFn] at v
  simp only [window,List.get_eq_getElem,List.getElem_ofFn,mark]
  split
  · exact d _ (by omega) (by omega)
  have a := w (j.val-404) (by omega)
  rwa [show (-2:Int)+↑(j.val-404:Nat)= -406+↑j.val by omega,
    show j.val-404=(-406+↑j.val+2:Int).toNat by omega] at a

theorem hit :
    (alarm p).fires x ↔ Drive x ∧ Fits x (-2) 10 (raw (state p)) := window_hit 10

theorem Here.detect (h : Here x q) (p : Bool) (t : Nat) :
    (alarm p).fires (run x t) ↔ ∃ i, t=404*i ∧ bitAt x i=p := by
  rw [hit,h.clock]
  constructor
  · rintro ⟨⟨i,rfl⟩,v⟩
    exact ⟨i,rfl,(v 9 (by decide)).trans (by cases p <;> decide)⟩
  rintro ⟨i,rfl,rfl⟩
  have z : 10≤width (state (bitAt x i)) := by cases bitAt x i <;> decide
  exact ⟨⟨i,rfl⟩,fun _ hi => (h.advance i).2.now _ (by omega)⟩

theorem Here.fires (h : Here x false) (t : Nat) :
    (alarm true).fires (run x t) ↔
      ∃ i, t=404*(i+1) ∧ run x (404*i+11) 11=true := by
  rw [h.detect]
  constructor
  · rintro ⟨i,e,f⟩
    cases i with
    | zero => rw [bitAt,Nat.mul_zero,run,h.read] at f;contradiction
    | succ i => exact ⟨i,e,((h.recur i).1.symm.trans f)⟩
  rintro ⟨i,e,f⟩
  exact ⟨i+1,e,(h.recur i).1.trans f⟩

theorem input.earliest (p : Bool) (t : Nat) (le : t≤404) :
    (alarm true).fires (run (input p) t) ↔ t=404 ∧ p=true := by
  rw [(input.ready p).1.fires]
  constructor
  · rintro ⟨i,e,f⟩
    have z : i=0 := by omega
    subst i
    exact ⟨by omega,(input.ready p).2.symm.trans f⟩
  rintro ⟨rfl,v⟩
  exact ⟨0,rfl,(input.ready p).2.trans v⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
