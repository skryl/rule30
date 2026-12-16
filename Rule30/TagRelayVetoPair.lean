import Rule30.TagRelayVetoRenew

/-! Apply the stationary construction to the same adversarial inputs
used in QueueVeto.collision. The two stationary histories cannot share
even a single complete post-deletion observation block, at arbitrary
relative offsets. The moving and stationary installations are distinct. -/
namespace Rule30.TagRelay.Veto
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass.Siren (after add)
open QueueVeto
open Head (triple)

def Related (c : QueueVeto.State) (y : Row) :=
  ∃x r s a b k, Loaded x r s a b ∧ c=after (beginAt r s a b) k ∧
    y=Home.orbit x k ∧ (∀n,n<k → ¬p.marked (after (beginAt r s a b) n))

def simulation : Simulation (@CTS.next p.prog) p.marked detector where
  Rel := Related
  finish := by
    rintro _ _ ⟨x,r,s,a,b,k,g,rfl,rfl,_⟩ h
    obtain ⟨rfl,v⟩ := (detected _ _ _ _ _).mp h
    refine ⟨period+965,?_⟩
    rw [Home.orbit,←run_add,g.spatial]
    exact ⟨done r s,by unfold anchor done;rw [Nat.mul_succ,Nat.add_assoc],Nat.lt_succ_self _,v⟩
  advance := by
    rintro _ _ ⟨x,r,s,a,b,k,g,rfl,rfl,safe⟩ h
    refine ⟨period,by decide,⟨x,r,s,a,b,k+1,g,?_,?_,?_⟩,?_⟩
    · rw [add];rfl
    · rw [Home.orbit,Home.orbit,Nat.mul_succ,run_add]
    · intro n l
      by_cases e : n=k
      · subst n;exact h
      exact safe _ (by omega)
    intro j l u
    rw [Home.orbit,←run_add,g.spatial] at u
    obtain ⟨m,e,w,z⟩ := u
    exact safe (trial r s) (by unfold anchor period at *;omega)
      ((detected _ _ _ _ _).mpr ⟨rfl,z⟩)

variable {x y : Row} {r s : Nat} {a b : Bool}

theorem Loaded.init (g : Loaded x r s a b) : simulation.Rel (beginAt r s a b) x :=
  ⟨x,r,s,a,b,0,g,rfl,by rw [Home.orbit,Nat.mul_zero,run],by intro _ u;omega⟩

theorem Loaded.input (g : Loaded x r s a b) :
    x 4=(!a) ∧ x 6=b ∧ x 7=true := by
  have u := Packet.cells g
  have z := Head.digits a b true
  exact ⟨u.1.trans (by simpa [Hub.first] using congrArg Bool.not z.1),u.2.1.trans z.2.1,u.2.2.trans z.2.2⟩

/-- An arbitrary quiet history cannot reproduce a marked block
starting anywhere after deletion, even with a different program gap. -/
theorem separates {r' s' : Nat} {a' b' : Bool}
    (g : Loaded x r s a b) (h : Loaded y r' s' a' b')
    (u : alert a b=false) (v : alert a' b'=true) (i j : Nat) (l : endTime r' s'≤j) :
    ∃d,d<87616 ∧ run x (i+d) sensor≠run y (j+d) sensor := by
  obtain ⟨k,le,f⟩ := (h.restart j l).mp ((source_iff _ _ _ _).mpr v)
  apply Classical.byContradiction
  intro e
  have q : found x (i+k) := by
    intro m w
    rw [Nat.add_assoc,show run x (i+(k+m)) sensor=run y (j+(k+m)) sensor from
      Classical.byContradiction (fun a => e ⟨k+m,by unfold period at le;omega,a⟩),run_add]
    exact f m w
  obtain ⟨_,_,_,b⟩ := (g.temporal _).mp q
  exact Bool.false_ne_true (u.symm.trans b)

/-- Direct comparison on the two true deletion histories of a
QueueVeto clash, for any clock modulus and any lower bound. -/
theorem pair (m lo : Nat) (pos : 0<m) :
    ∃r s d u v,lo≤r ∧ r+s+1≤lo+m ∧ Clash m r s d u v ∧
      (∀b,after (QueueVeto.start r s b) (done r s)=Start live) ∧
      ∃e : Encoding,
        (∀b : Bool,let z := e.row [!b,b,true]
          Loaded z r s (!b) b ∧ simulation.Rel (QueueVeto.start r s b) z ∧
          Stock.pin z (trial r s)=b ∧
          ∀j,endTime r s≤j → (Halts CTS.next p.marked (QueueVeto.start r s b) ↔
            ∃k,k<period ∧ found (run z j) k)) ∧
        (∀t,run (e.row [true,false,true]) t sensor≠run (e.row [false,true,true]) t sensor ↔
          ∃k,trial r s<k ∧ t=mark k) ∧
        ∀i j,endTime r s≤j → ∃k,k<87616 ∧
          run (e.row [true,false,true]) (i+k) sensor≠run (e.row [false,true,true]) (j+k) sensor := by
  obtain ⟨r,s,d,u,v,a,b,h⟩ := collision m lo pos
  obtain ⟨e,w⟩ := family r s
  have q := (w true false).1
  have z := (w false true).1
  refine ⟨r,s,d,u,v,a,b,h,sameQueue _ _,e,?_,differs q z,separates q z rfl rfl⟩
  intro e'
  have f := (w (!e') e').1
  exact ⟨f,f.init,f.pins.2.2.trans (by cases e' <;> rfl),f.restart⟩

end Rule30.TagRelay.Veto
