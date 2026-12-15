import Rule30.CompassGrowthCounterStopLoop
import Rule30.CenterEdge

/-!
A one-site control intervention. The stationary alarm changes
polarity, as do all the live labels through the first Y-zero.
The register values agree throughout that transfer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
open Queue.Flare (Socket terminal)
open Ruler (frame)
open Two (Config)

def edited (x y : Nat) := replace (seed x y) (terminal (x+y)) (odd y)
def sample (x y k : Nat) (z : Row) := view (x+y) k (run z k)

def opposite (c : Config PC) : Config PC :=
  let pc := match c.pc with
    | .test o b => PC.test o (!b)
    | .put o b => .put o (!b)
    | .stop => .stop
  {c with pc}

theorem changed (x y : Nat) :
    let r := terminal (x+y)
    edited x y r=(!seed x y r) ∧ ∀ i, i≠r → edited x y i=seed x y i := by
  dsimp only
  rw [shared]
  simp [edited,replace]
  intro i e
  simp [e]

theorem shield (x y : Nat) : Socket (edited x y) (x+y) := by
  have a := socket x y
  have b (i : Int) (h : i<terminal (x+y)) : edited x y i=seed x y i :=
    (changed x y).2 _ (Int.ne_of_lt h)
  constructor
  · intro i hi
    rw [b _ (by unfold terminal;omega)];exact a.1 _ hi
  rw [Center.words_equal (x:=edited x y) (y:=seed x y) (b:=Queue.Flare.gate (x+y))
    (fun i hi => b _ (by unfold terminal;omega))]
  exact a.2

theorem reversed (x y : Nat) :
    detector.eventually (edited x y) ↔ odd y=false := by
  have e : edited x y (terminal (x+y))=odd y := by simp [edited,replace]
  rw [←e,←(shield x y).exact]
  exact ⟨fun ⟨t,h⟩ => ⟨t,(fires _).mp h⟩,fun ⟨t,h⟩ => ⟨t,(fires _).mpr h⟩⟩

theorem apart (x y k : Nat) :
    Rightmost (sample x y k (edited x y)) (sample x y k (seed x y)) ((layout (x+y)).aux 0) := by
  let n := x+y
  let a := (layout n).aux 0
  have m : Rightmost (edited x y) (seed x y) (terminal n) := by
    obtain ⟨e,f⟩ := changed x y
    refine ⟨?_,fun i hi => f _ (Int.ne_of_gt hi)⟩
    unfold n
    rw [e]
    simp
  have g := Ruler.front m k
  have read (z : Row) (i : Int) :
      sample x y k z i=frame z k (offset n+i) := by
    rw [sample,view,PhaseReader.atSite,frame]
    change run z k (offset n+↑k+i)=_
    rw [show offset n+↑k+i=offset n+i+↑k by omega]
  constructor
  · change sample x y k (edited x y) a≠sample x y k (seed x y) a
    rw [read,read,show offset n+a=terminal n by unfold offset a;omega]
    exact g.1
  intro i hi
  rw [read,read]
  exact g.2 _ (by change a<i at hi;unfold offset;unfold a at hi;omega)

theorem flipped (x y k : Nat) (h : k≤2*y) :
    let q := layout (x+y)
    let a := sample x y k (seed x y)
    let b := sample x y k (edited x y)
    read q a=config x y k ∧ read q b=opposite (config x y k) := by
  let q := layout (x+y)
  let a := sample x y k (seed x y)
  let b := sample x y k (edited x y)
  let s := q.start 0+2*x+k
  obtain ⟨p,e⟩ := early x y k h
  have u := loop x y k
  dsimp only at u
  rw [e,p,encoded] at u
  have l : Live q a false s := by
    have v := gate q y u.1.valid
    have r : q.aux 0<q.ray 0 := q.d.tape.decreasing (Nat.lt_succ_self _)
    have g := u.1.rays
    rw [←p,e,p] at g
    exact v.transfer (fun i hi => g i (by change q.ray 0≤i at hi;change q.aux 0≤i;omega))
  have g := apart x y k
  have r : q.aux 0<q.ray 0 := q.d.tape.decreasing (Nat.lt_succ_self _)
  have v : Live q b false s := l.transfer (fun i hi => g.2 i (by change q.ray 0≤i at hi;change q.aux 0<i;omega))
  have d : b (q.aux 0)=(!a (q.aux 0)) := by
    exact (show ∀ b c : Bool, b≠c → b=(!c) by decide) _ _ g.1
  have f : read q a=config x y k := (u.2.2 True.intro).1
  refine ⟨f,?_⟩
  change read q b=_
  rw [←f,read,read,v.2.1,l.2.1,live_read q v,live_read q l,d]
  cases odd (s-q.start 0) <;> simp [state,opposite]

theorem causal (x y : Nat) :
    let q := layout (x+y)
    let a := sample x y (2*y) (seed x y)
    let b := sample x y (2*y) (edited x y)
    read q a=⟨.test false (odd y),x+y,0⟩ ∧
      read q b=⟨.test false (!odd y),x+y,0⟩ ∧
      exit q b=(!exit q a) ∧
      (detector.eventually (edited x y) ↔ ¬detector.eventually (seed x y)) := by
  let q := layout (x+y)
  let a := sample x y (2*y) (seed x y)
  let b := sample x y (2*y) (edited x y)
  have f := final_test x y
  rw [encoded] at f
  obtain ⟨l,_,u,c,e,_⟩ := f
  have t : read q a=⟨.test false (odd y),x+y,0⟩ := c
  obtain ⟨m,v⟩ := flipped x y (2*y) (Nat.le_refl _)
  rw [←m,t] at v
  have g := apart x y (2*y)
  have r : q.aux 0<q.ray 0 := q.d.tape.decreasing (Nat.lt_succ_self _)
  have k : Live q b false (q.finish 0) :=
    l.transfer (fun i hi => g.2 i (by change q.ray 0≤i at hi;change q.aux 0<i;omega))
  have d : b (q.aux 0)=(!a (q.aux 0)) :=
    (show ∀ b c : Bool, b≠c → b=(!c) by decide) _ _ g.1
  refine ⟨c,v,?_,?_⟩
  · change exit q b=(!exit q a)
    have z : exit q a=odd y := e
    have w : a (q.aux 0)=(!odd y) := u
    rw [z,exit,k.2.1,k.2.2.1,d,w]
    simp
  rw [reversed,detector_iff,odd]
  simp

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
