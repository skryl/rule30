import Rule30.TrackSpoolSpindleAxleDialMeterBridge

/-!
A single generated operand is enough to steer the timing measurement.
The edit takes place after the stored XOR, with the original receiver,
prefix and suffix all intact. The arrival date can change.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame)
open Bank (Boot)
open Weighted (Q)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

def path (p v : Program) (d : Bool) := p++(.slot true d::v)
def spot (T : Nat) (p : Program) := site (stop T p-362)
def whenAt (T : Nat) (p : Program) (b : Bool) := total T b p+173
def loadedBit (p : Program) (b d : Bool) := pin true d (finish p (key b))
def leaving (p : Program) (b d : Bool) := turn true d (finish p (key b))

variable {x : Row} {p v : Program} {T L : Nat} {b d f : Bool}

theorem scoring (T : Nat) (p v : Program) (b d : Bool) :
    stop T (path p v d)=stop T p-362-↑(cells v) ∧
    total T b (path p v d)=whenAt T p b+67+time v (leaving p b d) ∧
    finish (path p v d) (key b)=finish v (leaving p b d) := by
  have a := plus p (.slot true d::v) (key b)
  unfold stop whenAt total path leaving
  rw [a.1,a.2.1,a.2.2,cells,time,finish,
    show size (.slot true d)=362 by rfl,
    show ticks (.slot true d) (finish p (key b))=240 by rfl,
    show Dial.change (.slot true d) (finish p (key b))=turn true d (finish p (key b)) by rfl]
  exact ⟨by omega,by omega,rfl⟩

theorem entered (h : Boot x T L b) (p v : Program) (d : Bool) :
    let y := mount x T (cap (path p v d))
    Holds y (stop T p) (total T b p) ∧
      Start (frame y (total T b p)) (stop T p) (finish p (key b)) (.slot true d::cap v) := by
  have g : cap (path p v d)=p++(.slot true d::cap v) := by
    rw [cap,path,List.append_assoc,List.cons_append]; rfl
  obtain ⟨k,s⟩ := loaded h (cap (path p v d))
  have t : Start (frame (mount x T (cap (path p v d))) (beginAt T))
      (register T) (key b) (p++(.slot true d::cap v)) := by rw [←g];exact s
  have m := Start.skip p t
  rw [←Ruler.add] at m
  exact ⟨(k.part (by unfold stop;omega)).then (whole p t),m⟩

theorem control (h : Boot x T L b) (p v : Program) (d : Bool) (y : Row) (a : Nat) :
    let w := board x y T (path p v d) a
    w (spot T p)=d ∧
    frame w (total T b p+168) (spot T p)=d ∧
    frame w (whenAt T p b) (spot T p)=loadedBit p b d := by
  obtain ⟨r,s⟩ := entered h p v d
  have z := scoring T p v b d
  have q : stop T (path p v d)-24≤spot T p := by unfold spot site;omega
  have l : spot T p<stop T p := by unfold spot site;omega
  have m := r.keep (total T b p/12) (by omega) _ l
  rw [show 12*(total T b p/12)=total T b p by have := r.aligned;omega] at m
  have n := s.slot.literal
  have k := s.slot.kept
  have t := s.slot.read
  rw [←Ruler.add] at k t
  refine ⟨?_,?_,?_⟩
  · rw [board,install,if_neg (by omega),if_neg (by omega),←m]
    exact n
  · rw [board,preserved _ _ _ _ _ _ q]
    exact k
  rw [board,preserved _ _ _ _ _ _ q]
  exact t

theorem detour (h : Boot x T L b) (g : 24≤cells v)
    (e : finish (path p v (!d)) (key b)=Ruler.pulse (!f)) :
    let m := mount x T (cap (path p v d))
    let j := stop T (path p v d)
    let u := whenAt T p b
    let r := time v (leaving p b (!d))
    Holds m j (u+67) ∧ j+2*↑(67:Nat)≤spot T p ∧
      Input (frame (edit m u (spot T p)) 67) j r f := by
  let m := mount x T (cap (path p v d))
  let j := stop T (path p v d)
  let u := whenAt T p b
  let r := time v (leaving p b (!d))
  obtain ⟨c,l⟩ := entered h p v d
  have z := scoring T p v b d
  have z' := scoring T p v b (!d)
  have w : j+2*↑(67:Nat)≤spot T p := by unfold j spot site;omega
  have hh : Holds m j (u+67) := by
    have a : Holds m (stop T p-362) (total T b p+240) :=
      (c.part (by omega)).then (one l)
    rw [show u+67=total T b p+240 by unfold u whenAt;omega]
    exact a.part (by unfold j;omega)
  have change : Start (frame (edit m u (spot T p)) 67)
      (stop T p-362) (leaving p b (!d)) (cap v) := by
    have h := l.replace (!d)
    have a : pin true (!d) (finish p (key b))=(!(loadedBit p b d)) := by
      unfold loadedBit pin
      cases d <;> simp
    have b' : frame m u (spot T p)=loadedBit p b d := by
      unfold m u whenAt
      rw [Ruler.add]
      exact l.slot.read
    rw [edit,b',←a,show u=total T b p+173 from rfl,Ruler.add m (total T b p)]
    exact h
  have term : Input (frame (edit m u (spot T p)) 67) j r f := by
    have l' := Start.skip v change
    rw [z'.2.2] at e
    rw [e] at l'
    refine ⟨?_,?_,?_⟩
    · rw [show j=stop T p-362-↑(cells v) from z.1]
      exact whole v change
    · have a := hh.keep ((u+67)/12) (by omega)
      rw [show 12*((u+67)/12)=u+67 by have := hh.aligned;omega] at a
      intro i p'
      rw [behind _ _ _ _ (by omega),a _ (by omega)]
      exact head x T _ i p'
    rw [show j=stop T p-362-↑(cells v) from z.1]
    exact l'.reg
  exact ⟨hh,w,term⟩

theorem trigger (h : Boot x T L b) (g : 24≤cells v)
    (e : finish (path p v (!d)) (key b)=Ruler.pulse (!f)) (y : Row) (a : Nat) :
    let t := total T b (path p v (!d))
    let s := whenAt T p b
    let z := edit (board x y T (path p v d) a) s (spot T p)
    s<t ∧ Branch (frame z (t-s)) (stop T (path p v d)) (digit (a+t/12)) f := by
  let u := whenAt T p b
  let r := time v (leaving p b (!d))
  obtain ⟨hh,w,term⟩ := detour h g e
  have z' := scoring T p v b (!d)
  have zt : total T b (path p v (!d))=u+67+r := z'.2.1
  dsimp only
  rw [zt,show u+67+r-whenAt T p b=67+r by unfold u;omega]
  exact ⟨by unfold u;omega,switch hh (head x T _) w term y a⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
