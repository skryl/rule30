import Rule30.TrackSpoolSpindleAxleDialBoard

/-!
A fixed all-time observer sees the result of a program. Changing one
generated bit on the operand ray, after the conditional XOR write,
has the effect of changing the operand under the same observer.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Watch.Four.Rail (Same)
open Ruler (frame background)
open Bank (Entry eval Boot)
open Station (Beats instrument point reports)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400

def epoch (T i : Nat) := beginAt T+span i+821
def location (T m n i : Nat) :=
  Station.cell (target T m) (datum (line (register T) i)-6) (endAt T m) (epoch T i) n
def Control (x : Row) (u : Nat) (p : Int) (b : Bool) (e : Entry) (w : List Entry) :=
  let y := run x u
  let z := HiddenTile.Cascade.set y p (!(y p))
  y p=update e b ∧ z p=(!(y p)) ∧ (∀i,i≠p → z i=y i) ∧
    (reports x ↔ eval (e::w) b=true) ∧ (reports z ↔ eval (other e::w) b=true)

variable {x : Row} {T L : Nat} {b : Bool}

theorem west (h : Boot x T L b) (w : List Entry) :
    Same (view (plant x T w) (target T w.length)) background (-↑(22*endAt T w.length:Nat)) := by
  rw [←Int.zero_sub]
  apply restore
  rw [Station.steady (aligned h.2.1 _),focus]
  exact left (output h w)

theorem station (h : Boot x T L b) (w : List Entry) (n : Nat) :
    reports (receiver x T w n) ↔ eval w b=true := by
  have v := output h w
  have s : Launch (frame (view (plant x T w) (target T w.length)) (endAt T w.length)) 0
      (Axle.width (target T w.length) L) (!(eval w b)) := by
    rw [focus]
    exact ⟨v.near,v.blank⟩
  exact Station.detector (aligned h.2.1 _) (west h w) s n

theorem alarm (h : Boot x T L b) (p : List Entry) (e : Entry) (w : List Entry) (n : Nat) :
    let k := (p++e::w).length
    Control (receiver x T (p++e::w) n) (epoch T p.length) (location T k n p.length)
      (eval p b) e w := by
  let a := p++e::w
  let m := a.length
  let y := plant x T a
  let u := epoch T p.length
  let F := endAt T m
  let j := target T m
  let i := line (register T) p.length
  let z := datum i-6
  have len : m=p.length+(e::w).length := by unfold m a;rw [List.length_append]
  have l : j=lower i (e::w) := by
    unfold j target lower i line Bank.stop width
    rw [len]
    omega
  have tl : F-u=span (e::w).length+Bank.endTime-821 ∧ u≤F := by
    unfold F u epoch endAt span Bank.endTime
    rw [len,List.length_cons]
    omega
  have g : Beats F := aligned h.2.1 m
  have s := State.prefixRun (p:=p) (r:=e::w) (loaded h a)
  rw [←Ruler.add] at s
  have k : j≤z := by
    rw [l]
    unfold z lower Bank.stop line width datum site place
    rw [List.length_cons]
    omega
  have q : frame y u (datum i)=update e (eval p b) := by
    unfold u epoch
    rw [Ruler.add]
    exact s.write.2.2
  have mark : run (instrument (view y j) F n) u (Station.cell j z F u n)=
      frame y u (datum i) := by
    rw [Station.free (l:=by unfold Station.cell Station.point Station.cutoff;have := g.2;omega),
      Station.cell,show j+point F n-↑u+(z+6+↑u-(j+point F n))=datum i by unfold z;omega]
  change Control (instrument (view y j) F n) u (Station.cell j z F u n) _ _ _
  refine ⟨mark.trans q,if_pos rfl,fun _ o=>if_neg o,?_,?_⟩
  · exact (station h a n).trans (by unfold a;rw [Bank.append])
  have r : Launch (frame (Reel.change (frame y u) z (!(frame y u (datum i)))) (F-u))
      j L (!(eval (other e::w) (eval p b))) := by
    constructor
    · rw [tl.1,l,Reel.change,show z+6=datum i by unfold z;omega,←alter,
        show u=beginAt T+span p.length+821 from rfl,Ruler.add y (beginAt T+span p.length)]
      exact s.trial
    have c := blank h a u (by unfold u epoch;have := (ordered T m).1;omega)
    apply Pulse.front
    intro t f
    rw [Reel.change,HiddenTile.Cascade.set,if_neg (by
      have pos : register T<0 := (ordered T m).2.2.2
      unfold z datum site place i line
      omega)]
    exact c _ f
  rw [mark]
  exact (Bank.branch (n:=n) g tl.2 k (west h a) r).result

end Rule30.TrackSpool.Spindle.Axle.Dial
