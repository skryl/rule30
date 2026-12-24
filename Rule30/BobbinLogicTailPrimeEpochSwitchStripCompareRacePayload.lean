import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareRaceGate

/-! A single independently writable data pin next to the beacon.
The input bit is encoded against an isolated, fixed reference word.
The encoder does not use the opposing age. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race

private theorem backward {x y : Row} {t : Nat} (h : ∀r,r≤t → gate x r=gate y r)
    (j : Nat) (l : j<2*t+2) : read x 0 j=read y 0 j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases f : read x 0 j=read y 0 j
    · exact f
    have g : differs (read x 0) (read y 0) j := ⟨f,fun k hk => ih k hk (by omega)⟩
    have b := (approach g (j/2) (by omega)).1
    have a := h (j/2) (by omega)
    rcases (show j-2*(j/2)=0 ∨ j-2*(j/2)=1 by omega) with u|u
    · rw [u] at b
      exact False.elim (b (congrArg Prod.fst a))
    rw [u] at b
    exact False.elim (b (congrArg Prod.snd a))

theorem independent {x y : Row} {t : Nat} (h : ∀r,r≤t → gate x r=gate y r)
    (p : Bool) : target (beacon x t p) t=target (beacon y t p) t := by
  have g (j : Nat) (l : j<2*t+2) :
      Marker.slice (beacon x t p) (-3) 0 j=Marker.slice (beacon y t p) (-3) 0 j := by
    have a := backward h _ l
    rw [read,read,Marker.slice,Marker.slice,Rule30.run,Rule30.run] at a
    rw [Marker.slice,Marker.slice,Rule30.run,Rule30.run,beacon,beacon,a]
  have f := Marker.cone g t 1 (by omega)
  rw [←Marker.physical,←Marker.physical,Marker.slice,Marker.slice,
    show (-3:Int)-↑t-↑(1:Nat)= -2-↑t+ -2 by omega] at f
  exact f

theorem toggle (x : Row) (t : Nat) (p : Bool) :
    target (beacon x t p) t=(target (beacon x t false) t ^^ p) := by
  cases p with
  | false => simp
  | true =>
    have h := controls x t
    generalize target (beacon x t false) t=f at h ⊢
    generalize target (beacon x t true) t=g at h ⊢
    cases f <;> cases g <;> first | contradiction | rfl

def reference := word (literal false) 0

def mask (t : Nat) := !target (beacon reference t false) t

def payload (t : Nat) (p : Bool) := mask t ^^ p

theorem deliver {x : Row} {j t : Nat} (a : armed x) (h : first x j) (l : t<j) (ph : t%4=2)
    (p : Bool) :
    let y := beacon x t (payload t p)
    firstWrite y t=p ∧ secondWrite y t=p := by
  have g (r : Nat) (k : r≤t) : gate x r=gate reference r := by
    rw [reference,quiet]
    exact Classical.byContradiction (h.2 _ (by omega))
  obtain ⟨u,v⟩ := behind h l (payload t p)
  have w : firstWrite (beacon x t (payload t p)) t=p := by
    rw [firstWrite,write,v,Bool.true_or,independent g,toggle,payload,mask]
    generalize target (beacon reference t false) t=b
    cases b <;> cases p <;> rfl
  dsimp only
  refine ⟨w,?_⟩
  have e := (retain (atSource x t _ a) u ph v).2
  exact e.trans w

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race
