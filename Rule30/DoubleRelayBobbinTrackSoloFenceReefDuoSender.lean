import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoIsolation

/-! An actual change of the middle sender head, upstream of the write, changes the complementary third command and the later received appendant. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
variable {q b : Bool} {x : Row} {d : Int} {i n : Nat}

/-- At this phase the second command's high is the other payload
port. Substituting it changes the complementary third head without
changing the underlying length symbol. -/
theorem choose (h : Ready x d false b) (r : Bool) :
    Ready (store x (d+14) r) d false r := by
  apply h.replace 14 r
  · cases r <;> decide
  cases b <;> cases r <;> decide +kernel

def secondCut (x : Row) (n i : Nat) (r : Bool) :=
  store (run x (opening i+6)) (anchor n i+11) r

theorem senderControl (p : Data) (e : i<n) (u : (p i).1=true) (r : Bool) :
    let z := secondCut (board p n) n i r
    z (anchor n i+11)=r ∧ run z 7 (anchor n i+6)=(!r) ∧
    run z 18 (anchor n i-3)=true ∧ run z 30 (anchor n i-5)=r ∧
    Result (run z 30) (detector n i) (flight n) true r := by
  have a := turn (aligned p e)
  rw [u,view,←run_add] at a
  have k := turn (choose a r)
  rw [show anchor n i-3+14=anchor n i+11 by omega,
      show anchor n i-3-3=anchor n i-6 by omega] at k
  rw [Bool.not_false] at k
  have w := ((shared p e).after (opening i+6)).modify (anchor n i+11) r
  have c := (pick k).2
  rw [←run_add,show anchor n i-6+12=anchor n i+6 by omega,Bool.true_and] at c
  have z := (register (move k 1)).1
  rw [←run_add,show anchor n i-6-6*↑(1:Nat)+9=anchor n i-3 by omega] at z
  have y := move k 2
  rw [←run_add,show anchor n i-6-6*↑(2:Nat)=anchor n i-18 by omega] at y
  have f := (register y).2.1
  rw [show anchor n i-18+13=anchor n i-5 by omega,Bool.true_and] at f
  have l := margin e
  have g := remaining e
  refine ⟨by simp [secondCut,store],?_,?_,?_,?_⟩
  · exact (w.value (t:=7) (s:=anchor n i+6) (by unfold detector at *;omega)).trans c
  · exact (w.value (t:=18) (s:=anchor n i-3) (by unfold detector at *;omega)).trans z
  · exact (w.value (t:=30) (s:=anchor n i-5) (by unfold detector at *;omega)).trans f
  exact (result y e).copy (w.after 30) (by omega)

theorem separate (e : i<n) (f : j<n) (h : i≠j) (r : Bool)
    (p : Data) {t : Nat} (l : t≤arrival n j+22) :
    edited (board p n) (opening i+6) (anchor n i+11) r (detector n j) t=
      run (board p n) t (detector n j) := by
  apply far
  unfold detector anchor
  unfold arrival opening at l
  rcases Nat.lt_or_gt_of_ne h with h|h
  · have m := sep n h
    unfold pitch opening at *
    omega
  have m := sep n h
  unfold pitch opening at *
  omega

/-- Even on the edited sender, starting the receiver at tick zero
and waiting for its first 00 needs no reset. -/
theorem changed (p : Data) (e : i<n) (u : (p i).1=true) (r : Bool) :
    Valid (edited (board p n) (opening i+6) (anchor n i+11) r (detector n i))
      (arrival n i) true r := by
  apply connect p e _ _ (senderControl p e u r).2.2.2.2
  · intro j l
    apply far
    unfold detector
    omega
  intro j
  rw [edited,if_neg (by omega),secondCut,←run_add,
      show opening i+36+j-(opening i+6)=30+j by omega]

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
