import Rule30.TwoRenewCompareSplice

/-!
The stationary orbit after a single raw intervention. Toggling
one comparison bit changes just that occurrence, preserving the
interpreted effect of the entire remaining comparison schedule.
-/
namespace Rule30.Two.Renewal.Compare
open Feedback.Five (Device State detector)
open Feedback Control Recurrent Recurrent.Line
open Wall (place stripe)

def wireSite (d : Device) (k : Nat) : Int := 6*↑(d.turns+d.delay)-6*k-1

def edited (d : Device) (s : State) (k : Nat) :=
  toggle (run (d.board s) (13*k)) (wireSite d k)

theorem one (d : Device) (s : State) (k : Nat) (i : Int) :
    edited d s k i≠run (d.board s) (13*k) i ↔ i=wireSite d k := toggle_one _ _ _

theorem literalSeq {x y : Row} {v : Device} {s : State} {side bit : Bool}
    (h : ((loadBit side bit).seq v).Live x y s) :
    x (-1)=bit ∧ ((loadBit side (!bit)).seq v).Live (toggle x (-1)) y s := by
  obtain ⟨a,e⟩ := literal h.split.1
  refine ⟨a,?_⟩
  change Five.Held _ (Dense.load ((loadBit side (!bit)).tape++v.tape) y) _
  rw [Device.tape_append]
  exact e

private theorem probe (u v : Device) (side bit : Bool) (s : State) :
    let d := u.seq ((loadBit side bit).seq v)
    let e := u.seq ((loadBit side (!bit)).seq v)
    run (d.board s) (13*u.cost) (wireSite d u.cost)=bit ∧
      ∀ t, detector.fires (run (edited d s u.cost) t) ↔ 13*u.cost+t=d.date ∧ e.action s=0 := by
  let d := u.seq ((loadBit side bit).seq v)
  let k := d.delay
  let r := d.seed k s
  let z := run (d.board s) (13*u.cost)
  let j := wireSite d u.cost
  let f := (loadBit side (!bit)).seq v
  let y := frame r u.cost
  have h : ((loadBit side bit).seq v).Live y (Five.Seal.tape (Line.clock k stripe))
      (u.action s) := (Device.start d k s).split.2
  obtain ⟨b,g⟩ := literalSeq h
  have n : d.turns=u.cost+f.turns := by
    simp only [Device.turns,d,f,Device.cost_seq,load_cost]
    omega
  have c : f.Clear k := Device.generous (d:=f) (e:=d) (by unfold Device.turns at n;omega)
  have p (i : Int) : z i=y (i-6*↑(f.turns+k)) := by
    change run (place r (d.turns+k)) _ _=frame r _ _
    unfold place frame
    rw [translate]
    congr 1 <;> omega
  have vj : j=6*↑(f.turns+k)-1 := by
    change (6*↑(d.turns+k)-6*↑u.cost-1:Int)=6*↑(f.turns+k)-1
    omega
  change z j=bit ∧ ∀ t, detector.fires (run (toggle z j) t) ↔ _
  refine ⟨by rw [p,vj,show 6*↑(f.turns+k)-1-6*↑(f.turns+k)=(-1:Int) by omega,b],?_⟩
  have e : toggle z j=place (toggle y (-1)) (f.turns+k) := by
    funext i
    unfold toggle place
    rw [p,vj]
    dsimp only
    split <;> split <;> first | rfl | omega
  intro t
  rw [e,Device.Live.pulse g c t]
  apply and_congr _ Iff.rfl
  change t=13*(f.turns+k)+4 ↔ 13*u.cost+t=13*(d.turns+k)+4
  omega

theorem Splice.probe {d e : Device} {k : Nat} {side bit : Bool}
    (h : Splice d e k side bit) (s : State) :
    run (d.board s) (13*k) (wireSite d k)=bit ∧ ∀ t,
      detector.fires (run (edited d s k) t) ↔ 13*k+t=d.date ∧ e.action s=0 := by
  obtain ⟨u,v,rfl,rfl,rfl⟩ := h
  exact Compare.probe u v _ _ _

theorem station_row (a b x y : Nat) :
    (station a b x y).row []=(search a b x y).board 4 :=
  Reach.Race.Station.built _ _

def rawSite (b i j : Nat) (s : Bool) : Int :=
  6*↑(2049*(turns b+106):Nat)-6*↑(address (width b) i j s)-1

def rawTick (b i j : Nat) (s : Bool) := 13*address (width b) i j s

def modified (a b x y i j : Nat) (s : Bool) :=
  toggle (run ((station a b x y).row []) (rawTick b i j s)) (rawSite b i j s)

theorem switch (a b x y : Nat) (s : Bool) {i j : Nat} (l : i<b+1) (p : j<width b) :
    run ((station a b x y).row []) (rawTick b i j s) (rawSite b i j s)=
      select s ((xs a b x i).testBit j) ((ys b y i).testBit j) ∧ ∀ t,
    detector.fires (run (modified a b x y i j s) t) ↔
      rawTick b i j s+t=13*(2049*(turns b+106))+4 ∧
      ∃ k, k<b+1 ∧ equal (replace (xs a b x) (!s) i j k) (replace (ys b y) s i j k) (width b)=true := by
  have h := (splice (width b) (xs a b x) (ys b y) s l p).probe 4
  have z : (search a b x y).turns+(search a b x y).delay=2049*(turns b+106) := by
    rw [Device.delay,Device.turns,length];omega
  have u : batch (width b) (xs a b x) (ys b y) (b+1)=search a b x y := rfl
  simp only [edited,wireSite,Device.date,u,z,result,
    show ∀ b, Five.Latch.level b true=0 ↔ b=true by decide,passed_iff] at h
  simp only [modified,station_row,rawTick,rawSite]
  exact h

end Rule30.Two.Renewal.Compare
