import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetterLocal

/-! The first positive rank comes from the input. All earlier sender and receiver words agree with the cyclic-tag machine. Two unchanged high-pair detectors locate the actual sender and the later generated 110. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Letter.Array
open Door
variable {g n i j t : Nat} {p : Data} {x : Row} {y : Int}

def timer (g j : Nat) := 4+30*(g*(j+1))
def station (g n : Nat) : Int := 15*↑(g*n)
def steps (g j : Nat) := 5*(g*(j+1))

theorem timer_eq (g i : Nat) : timer g i=4+6*steps g i := by
  unfold timer steps;omega

theorem departure (g n i : Nat) : loc g n i=station g n+3*↑(steps g i) := by
  unfold loc station steps
  rw [Nat.add_assoc n i 1,Nat.mul_add]
  omega

theorem arrival (g n i : Nat) : loc g n i=0+3*↑(steps g (n+i)) := by
  unfold loc steps;omega

theorem pos (v : 2≤g) (j : Nat) : 0<steps g j := by
  unfold steps
  have := Nat.mul_pos (show 0<g by omega) (show 0<j+1 by omega)
  omega

theorem startSilent (c : y%3=0) (u : ∀j≤y+6,x j=stock j) (l : t<4) :
    ¬flash x y t := by
  have r (k : Nat) (v : k≤4) : run x k (y+2)=stock (y+2+3*↑k) := by
    rw [light_cone (y:=stock) (fun j _ m => u _ (by omega)),evolution]
  rw [flash,r _ (by omega),r _ (by omega),
      show y+2+3*↑(t+1)=y+2+3*↑t+3 by omega]
  exact (stockQuiet _).resolve_right (by omega)

theorem join (c : y%3=0) (u : ∀j≤y+6,x j=stock j) (h : heard (run x 4) y t) :
    heard x y (4+t) := by
  constructor
  · rw [flash,show 4+t+1=4+(t+1) by omega,run_add,run_add]
    exact h.1
  intro j l a
  by_cases b : j<4
  · exact startSilent c u b a
  apply h.2 (j-4) (by omega)
  rw [flash,←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)]
  exact a

theorem quiet (y : Int) (e : y%3=0) (t : Nat) : ¬flash stock y t := by
  rw [flash,evolution,evolution,show y+2+3*↑(t+1)=y+2+3*↑t+3 by omega]
  exact (stockQuiet _).resolve_right (by omega)

/-- On the first sweep the input triple is consumed at one fixed
station. On the second its appendant appears at the other. -/
theorem reads (e : i<n) (v : 2≤g) (u : Leading (mark p) i) :
    let y := board g n p
    let w := source n (mark p)
    sender y (station g n) (timer g i)=partAt w i ∧
    receive y 0 (timer g (n+i))=partAt w (n+i) := by
  have a := openSlot e v u
  have b := signal a (departure g n i) (pos v _)
  have c := signal a (arrival g n i) (pos v _)
  dsimp only
  rw [read _ e,generated e u,timer_eq,timer_eq,senderLater _ _ _ _
      (by have := pos v i;omega),receiveLater _ _ _ _ (by have := pos v (n+i);omega)]
  exact ⟨b.1,c.2⟩

theorem shared (e : i<n) (v : 2≤g) (u : Leading (mark p) i) :
    ∀j≤i,let y := board g n p
         let w := source n (mark p)
         sender y (station g n) (timer g j)=partAt w j ∧
         receive y 0 (timer g (n+j))=partAt w (n+j) :=
  fun j l => reads (by omega) v (fun k a => u k (by omega))

/-- Unselected rank. Both double highs and the double low are tested
on every tick, with no period, start command or counter supplied. -/
theorem first (e : i<n) (v : 2≤g) (u : Leading (mark p) i) (m : mark p i=true) :
    let y := board g n p
    heard y (station g n) (timer g i) ∧ heard y 0 (timer g (n+i)) ∧
    First y (timer g (n+i)+1) := by
  have a := openSlot e v u
  rw [m] at a
  have b := departure g n i
  have w : ∀j≤station g n+6,board g n p j=stock j := by
    intro j l
    have s : 5≤steps g i := by
      have := pos v i
      unfold steps at *
      omega
    exact clear u v (by omega)
  have d : 0≤station g n := by unfold station;omega
  have f := a.station (n:=g*(n+i+1)) rfl
  refine ⟨?_,?_,?_⟩
  · rw [timer_eq]
    exact join (by unfold station;omega) w (a.hear b)
  · rw [timer_eq]
    exact join (by decide) (fun j l => w _ (by omega)) (a.hear (arrival g n i))
  rw [show timer g (n+i)+1=4+(30*(g*(n+i+1))+1) by unfold timer;omega]
  exact attach (fun j l => w _ (by omega)) ⟨f.2.mpr rfl,f.1⟩

end Letter.Array

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
