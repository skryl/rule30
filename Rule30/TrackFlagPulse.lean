import Rule30.TrackFlagPrefix

/-! Reduce the delayed false trigger to a single finite measurement.
The prefix theorem and this reduction use the kernel. The measured bit
'Observed' is explicitly a hypothesis of the conclusions that need it. -/
namespace Rule30.TrackFlag.Fixed
open TrackBeacon (Word)
open ForwardLoom.B75
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable (p : Two.CM.Table) (s : Two.CM.State) (b : Bool) (y : Word)

def reference := (mount false commonTape []).x
def Observed := run reference 1062153 17=true

theorem commonCell (q : Nat) (j : Int) (l : j<2111083) :
    (scheduled q b (raw p s) y).x j=(scheduled q b commonTape []).x j := by
  by_cases h : j<13243
  · change arranged q b (raw p s) y j=arranged q b commonTape [] j
    simp only [arranged,Diagonal.station,if_pos h]
  let k := (j-13243).toNat
  have e : j=13243+↑k := by unfold k;omega
  obtain ⟨v,d⟩ := prefixRaw p s
  have g : k<commonTape.length := by rw [commonLength];omega
  change arranged q b (raw p s) y j=arranged q b commonTape [] j
  rw [e,readAt,readAt,←d,List.append_assoc,List.append_assoc,List.getElem?_append_left g,
    List.append_nil,List.getElem?_append_left g]

theorem measured :
    Diagonal.data (plant p s false y).x 1=run reference 1062153 17 := by
  change run (plant p s false y).x 1062153 17=_
  apply light_cone
  intro j _ l
  exact commonCell p s false y 0 j (by omega)

theorem trigger (e : Observed) :
    Diagonal.data (plant p s false y).x 1=true := (measured p s y).trans e

theorem alarm (e : Observed) (dense : Bool) (t : Nat) :
    test count dense (plant p s false y).x t ↔
      ∃m,t=1048576*m+15679 ∧ m%2=1 ∧ 3≤m := by
  rw [sensor (plant p s false y).armed]
  constructor
  · rintro ⟨m,f,g,n,h,u⟩
    have z : n≠0 := by
      intro q
      subst n
      exact Bool.false_ne_true ((pickup 0 false (raw p s) y).symm.trans u)
    exact ⟨m,f,g,by omega⟩
  rintro ⟨m,f,g,h⟩
  exact ⟨m,f,g,1,by omega,trigger p s y e⟩

theorem premature (e : Observed) (lag : Nat → Nat) : ¬Supply p s b y lag := by
  cases b with
  | true => exact veto p s y lag
  | false =>
    intro h
    have low := Mount.quiet h 1 (by decide)
    change Schedule.grant 0 (plant p s false y).x 1=false at low
    rw [alwaysOn] at low
    exact Bool.false_ne_true (low.symm.trans (trigger p s y e))

theorem rejects (e : Observed) (z : Nat) (dense : Bool) (d : Nat) :
    (¬∃t,Stop Two.CM.example3 ⟨0,0,z⟩ b y t) ∧
    ∃t≥d,test count dense (plant Two.CM.example3 ⟨0,0,z⟩ b y).x t := by
  refine ⟨loop b y z,?_⟩
  cases b with
  | true => exact forced _ _ y dense d
  | false =>
    exact (detects (plant _ _ false y).armed dense d).mpr ⟨1,trigger _ _ y e⟩

end Rule30.TrackFlag.Fixed
