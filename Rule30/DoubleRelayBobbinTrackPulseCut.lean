import Rule30.DoubleRelayBobbinTrackPulseCutGraph
import Rule30.ForwardLoomB75PulseThree

/-! A finite obstruction to silent B75 streams. The reduction below
is kernel checked. The remaining closed computation `trial = []`
is an explicit hypothesis, independently executable in Lean and Python. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseCut
open ForwardLoom.B75.Pulse
set_option Elab.async false

def schedule : Plan :=
  [(1,0),(1,0),(1,1),(1,1),(1,1),(4,3),(1,1),(2,4),(4,2),(3,1),
   (2,2),(2,2),(2,2),(1,7),(2,1),(4,2),(3,2),(4,6),(2,5),(5,3),
   (6,3),(4,3),(10,4),(7,6),(10,8),(8,6),(18,6),(16,10),(25,16),(6,12),
   (8,10),(5,5),(31,5),(6,3),(6,8),(6,14),(5,5),(8,4),(7,12),(6,10),
   (13,8),(19,2),(7,6),(10,7),(4,2),(6,3),(4,3),(6,3),(4,4),(2,5),
   (6,5),(9,0)]

def trial := reduce 5 begin schedule

theorem span : cost schedule = 578 := by decide +kernel

attribute [local irreducible] trial
variable {x : Row} {q : CTS.Program} {c : CTS.Config q}

theorem packets (empty : trial=[]) (h : ForwardLoom.B75.Pulse.Ready x) (j : Nat) :
    ∃i,j≤i ∧ i≤j+578 ∧ high x i := by
  rw [← span]
  unfold trial at empty
  exact forced h schedule empty j

theorem receipts (empty : trial=[]) (h : ForwardLoom.B75.Pulse.Ready x) (t : Nat) :
    ∃s,t≤s ∧ s<t+4632 ∧ pop (run x s) := by
  obtain ⟨i,l,r,u⟩ := packets empty h (t/8)
  exact ⟨8*i+7,by omega,by omega,(h.exact _).mpr ⟨_,rfl,u⟩⟩

theorem impossible (empty : trial=[]) (h : ForwardLoom.B75.Pulse.Ready x) (j : Nat)
    (quiet : ∀i,j≤i → i≤j+578 → (iterateSource CTS.next c i).tape.head?=some false) :
    ¬Serial x c := by
  intro s
  obtain ⟨i,l,r,u⟩ := packets empty h j
  have b := quiet i l r
  have p : (iterateSource CTS.next c i).tape ≠ [] := by
    intro z
    rw [z] at b
    contradiction
  have t := (s i p).mp u
  rw [High,b] at t
  contradiction

theorem bits {u : List Bool} {k : Nat} (w : c.tape=List.replicate k false++u)
    (i : Nat) (l : i<k) : (iterateSource CTS.next c i).tape.head?=some false := by
  induction i generalizing k c with
  | zero =>
    cases k with
    | zero => contradiction
    | succ k => simp [iterateSource,w,List.replicate_succ]
  | succ i ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [show i+1=1+i by omega,Code.plus]
      apply ih (k:=k) _ (by omega)
      change (CTS.next c).tape = _
      simp [CTS.next,w,List.replicate_succ]

theorem zero_run (empty : trial=[]) (h : ForwardLoom.B75.Pulse.Ready x) (j : Nat) (u : List Bool)
    (w : (iterateSource CTS.next c j).tape=List.replicate 579 false++u) :
    ¬Serial x c := by
  apply impossible empty h j
  intro i l r
  rw [show i=j+(i-j) by omega,Code.plus]
  exact bits w _ (by omega)

end Rule30.DoubleRelay.Bobbin.Track.PulseCut
