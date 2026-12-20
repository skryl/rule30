import Rule30.TrackSpoolSpindleAxleBankRepeat

/-!
A one-cell intervention at a generated control register changes
the stationary result exactly as changing that register before
the remainder of the bank. It never changes the receiver.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Watch.Four.Rail (Same)
open Ruler (frame background)
open Station (Beats Test instrument point trial reports)
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800

def receiver (x : Row) (T : Nat) (w : List Entry) (n : Nat) :=
  instrument (view (plant x T w) (target T w.length)) (endAt T w.length) n
def epoch (T m i : Nat) := beginAt T m+time i+2
def location (T m n i : Nat) :=
  Station.cell (target T m) (line (register T m) i-2) (endAt T m) (epoch T m i) n

def Control (x : Row) (u : Nat) (p : Int) (b : Bool) (w : List Entry) :=
  let y := run x u
  y p=(!b) ∧ (reports x ↔ eval w b=true) ∧
    ∀d : Bool,let z := HiddenTile.Cascade.set y p (!d)
    z p=(!d) ∧ (∀i,i≠p → z i=y i) ∧ (reports z ↔ eval w d=true)

variable {x : Row} {T u n L : Nat} {j z : Int} {b d f : Bool} {w r : List Entry}

theorem branch (g : Beats T) (e : u≤T) (l : j≤z)
    (a : Same (view x j) background (-↑(22*T:Nat)))
    (h : Launch (frame (Reel.change (frame x u) z d) (T-u)) j L (!f)) :
    Test (trial x j z T u n d) T u n f := by
  refine ⟨g,e,Station.beforeEdit g e l a,_,_,⟨h.near,h.blank⟩,?_⟩
  intro v c
  let y := Reel.change (frame x u) z d
  have q : run (trial x j z T u n d) (T-u+v) 0 =
      run (view y (j+point T n-↑u)) (T-u+v) 0 :=
    light_cone (fun i r _ => Station.suffix i (by unfold Station.cutoff;omega))
  rw [q,Station.moved,focus,view,←Ruler.add,frame]
  congr 1
  omega

theorem Boot.west (h : Boot x T L b) (w : List Entry) :
    Same (view (plant x T w) (target T w.length)) background (-↑(22*endAt T w.length:Nat)) := by
  rw [←Int.zero_sub]
  apply restore
  rw [Station.steady (aligned h.2.1 _),focus]
  exact left (h.output w)

theorem Boot.alarm (h : Boot x T L b) (p w : List Entry) (n : Nat) :
    let k := (p++w).length
    Control (receiver x T (p++w) n) (epoch T k p.length) (location T k n p.length)
      (eval p b) w := by
  let a := p++w
  let m := a.length
  let y := plant x T a
  let u := epoch T m p.length
  let F := endAt T m
  let j := target T m
  let i := line (register T m) p.length
  have len : m=p.length+w.length := by unfold m a;rw [List.length_append]
  have l : j=lower i w := by
    unfold j target lower i line stop width
    rw [len]
    omega
  have tl : F-u=time w.length+endTime-2 ∧ u≤F := by
    unfold F u epoch endAt time endTime
    rw [len]
    omega
  have g : Beats F := aligned h.2.1 m
  have z := h.loaded a
  have s := State.prefixRun (p:=p) (r:=w) z
  rw [←Ruler.add] at s
  have k : j≤i-2 := by rw [l];unfold lower stop line;omega
  have q : frame y u (i+4)=(!(eval p b)) := by
    unfold u epoch
    rw [Ruler.add]
    exact s.probe
  change Control (instrument (view y j) F n) u (Station.cell j (i-2) F u n) _ _
  refine ⟨?_,?_,?_⟩
  · rw [Station.free (l:=by unfold Station.cell Station.point Station.cutoff;have := g.2;omega),
      Station.cell,show j+point F n-↑u+(i-2+6+↑u-(j+point F n))=i+4 by omega]
    exact q
  · exact (h.station a n).trans (by unfold a;rw [append])
  intro d
  refine ⟨if_pos rfl,fun i z=>if_neg z,?_⟩
  have r : Launch (frame (Reel.change (frame y u) (i-2) (!d)) (F-u)) j L (!(eval w d)) := by
    constructor
    · rw [tl.1,l,Reel.change,show i-2+6=i+4 by omega,←edit,show u=beginAt T m+time p.length+2 from rfl,
        Ruler.add y (beginAt T m+time p.length)]
      exact s.trial d
    have c := h.blank a u (by unfold u epoch beginAt;omega)
    apply Pulse.front
    intro t r
    rw [Reel.change,HiddenTile.Cascade.set,if_neg (by
      have pos : register T m<0 := (ordered T m).2.2.2
      have sep : register T m+4<0 := by
        have v := (distances T m).2.2
        unfold register start
        omega
      unfold i line
      omega)]
    exact c _ r
  exact (branch (n:=n) g tl.2 k (h.west a) r).result

end Rule30.TrackSpool.Spindle.Axle.Bank
