import Rule30.CompassBellApertureSevenSoundPortDuoControl

/-! The stationary detector coincides with emptiness along the
actual command path. Neither the launch index nor its duration
is supplied to the detector or used in the 39-bit encoder. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
open Rotor.Front.Pair.Compass
open Queue Tower.Sentry
open Canal.Age (Run)

def Empty (c : Fast.Clock) :=
  ∃ i u,Run program c 0 i u ∧ c.parse (c.row u) (3*i) []=true

variable (a b : Bool)

theorem pathTest : Empty (clock a b) ↔ halts a b := by
  constructor
  · rintro ⟨i,u,p,q⟩
    have g : (clock a b).E+u=Queue.launch (3*i) (source a b i).tape :=
      p.edge (w:=tape a b) rfl
    exact ⟨i,(((clock a b).parsed g ..).mp q).2.symm⟩
  intro h
  obtain rfl := (decision a b).mp h
  exact ⟨_,_,path a,((stopped a).2.1 ..).mpr ⟨rfl,rfl⟩⟩

theorem result :
    let c := clock a b
    let x := code.row (tape a b)
    x=c.x ∧ c.Loaded program ∧ Armed x ∧
    (alarmBit.eventually x ↔ Empty c) ∧
    (Failed x ↔ Empty c) ∧
    (Rings x ↔ ¬halts a b) := by
  intro c x
  have g := verdict a b
  refine ⟨encoded a b,loaded a b,?_,g.1.trans (pathTest a b).symm,
    g.2.1.trans (pathTest a b).symm,g.2.2⟩
  unfold x
  rw [encoded]
  cases b
  · exact (deliver a).1
  exact (ongoing a).1

theorem positive :
    let c := clock a false
    let x := c.x
    let r := rank a
    let t := time a
    let z := Canal.Fork.viewed c r t 0
    Run program c 0 (index a) (strobe a) ∧
    c.parse (c.row (strobe a)) (3*index a) []=true ∧
    (∀k,c.parse z k []=false) ∧
    run x t (c.tap r+↑t)=true ∧ Veto x t (c.tap r+↑t) ∧
    t<signal a ∧ Clear x (rounds a) ∧
    Last (run x (signal a)) a ∧ Break x (date a) := by
  intro c x r t z
  have h := deliver a
  refine ⟨path a,((stopped a).2.1 ..).mpr ⟨rfl,rfl⟩,(eraseTerminal a).2,
    terminal a,?_,by cases a <;> decide,h.2.1,h.2.2.2⟩
  unfold x c r
  rw [terminalTap]
  exact terminalVeto a

theorem slow :
    let c := clock true false
    let x := c.x
    let z := Canal.Fork.viewed c 4 66 0
    Run program c 0 1 33 ∧
    c.parse (c.row 33) 3 [false]=true ∧
    (∀k v,c.parse z k (false::v)=false) ∧
    run x 66 (c.tap 4+66)=false ∧ Veto x 66 (c.tap 4+66) ∧
    Veto x 114 133 ∧ Veto x 706 5 ∧ Veto x 706 6 ∧
    run x 706 4=true ∧ Break x 714 := by
  intro c x z
  have h := deliver true
  refine ⟨(nextHead true false).1,child.2.1,eraseChild.2,?_,?_,terminalVeto true,
    localVeto.1,localVeto.2,h.2.2.2.1.1,h.2.2.2.2⟩
  all_goals unfold c; rw [second]
  · exact child.2.2.2.2.2
  exact childVeto

theorem negative (n : Nat) :
    let c := clock a true
    Rings c.x ∧ (∀j,sample c.x j=true) ∧
      ∃ i u,n≤i ∧ i≤u ∧ Run program c 0 i u ∧
        c.parse (c.row u) (3*i) [true,true]=true ∧
        (source a true (i+1)).tape=[true,false] ∧
        (source a true (i+2)).tape=[false,true,true] := by
  intro c
  refine ⟨(ongoing a).2.1,fun j=>((ongoing a).2.2 j).1,?_⟩
  obtain ⟨i,l,g,f⟩ := productive a n
  obtain ⟨u,h,p,q,_⟩ := active a i
  rw [g] at q
  exact ⟨i,u,l,h,p,q,f⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
