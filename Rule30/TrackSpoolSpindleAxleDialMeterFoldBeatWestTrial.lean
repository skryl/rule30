import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestSource

/-!
A diagnostic on the real source mark. The checkpoint in the proof
is a row already reached by Rule 30 after the one-cell substitution.
It is not an extra preparation in the experiment.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Ruler (frame)
open Zero (Pending)
open Bank (Mark)
set_option maxRecDepth 6300
set_option maxHeartbeats 3400000

def trial (x : Row) (u : Nat) (p : Int) (d : Bool) (r : Nat) :=
  view (Rule30.run (Guard.trial x u p d) (r-u)) (-(r:Int))

def Ready (x : Row) (r : Nat) (w : Script) (b : Bool) :=
  Gates.Ready x (Gates.tape r w) r (Gates.acc b)

variable {x : Row} {j z : Int} {t u n T L m : Nat} {v b d : Bool}

theorem cut (h : Pending x j (t+wait n v) true) (a : 12∣t)
    (g : u≤T) (l : T≤t) (k : 12∣T) (r : j+2*↑(T-u:Nat)≤z+6)
    (w : Script) (d : Bool) :
    Guard.changed (base x j t w) u z d T=
      Port.mount (Guard.changed x u z d T) (goal j (t+144) w) j (t-T) := by
  have f := Guard.trimmed h a k l (goal j (t+144) w)
  have q : Agree (base x j t w) x (j-24) := fun _ _=>if_neg (by omega)
  funext i
  by_cases e : j-24≤i
  · rw [Guard.same q _ _ _ _ _ e,Port.mount,Drive.board,if_neg (by omega)]
  rw [Guard.lower _ g z d r i (by omega),base,f,Port.mount,Port.mount,Drive.board,
    Drive.board,if_pos (by omega),if_pos (by omega)]

theorem switch (h : Pending x j (t+wait n v) true) (a : 12∣t)
    (g : u≤T) (l : T≤t) (k : 12∣T) (r : j+2*↑(T-u:Nat)≤z+6)
    (p : Pending (Guard.changed x u z d T) j (t-T+wait m b) true) (w : Script) :
    Ready (trial (wire x j t w) u (Guard.pin z u (offset j (t+144))) d (t+144))
      (t+144) w (decide (m=0) && !b) := by
  let y := Port.mount (Guard.changed x u z d T) (goal j (t+144) w) j (t-T)
  have e : trial (wire x j t w) u (Guard.pin z u (offset j (t+144))) d (t+144)=
      view (frame y (t-T+144)) (j-193-15) := by
    funext i
    rw [trial,wire,view,Guard.branch,Nat.add_sub_of_le (show u≤t+144 by omega),
      view,view]
    have q : Guard.changed (base x j t w) u z d (t+144)=frame y (t-T+144) := by
      unfold y
      rw [←cut h a g l k r w d,Guard.changed,Guard.changed,←Ruler.add,
        show T-u+(t-T+144)=t+144-u by omega]
    rw [q,offset,show j-193-15+2*↑(t+144:Nat)-↑(t+144:Nat)+(-↑(t+144:Nat)+i)=
      j-193-15+i by omega]
  obtain ⟨c,f⟩ := Port.release p (by omega) (goal j (t+144) w)
  have p0 : (∀i,i<j-193 → frame y (t-T+144) i=goal j (t+144) w i) := c
  have p1 : frame y (t-T+144) (j-193)=(decide (m=0) && !b) := f
  rw [e]
  constructor
  · intro i u
    rw [view,p0 _ (by omega),goal,view,show 15-(j-193)+(j-193-15+i)=i by omega,
      Gates.station,if_pos u]
  intro i u
  rw [view]
  by_cases e : i=14
  · subst i
    rw [show j-193-15+(↑(14:Nat)+1)=j-193 by omega,p1]
    exact (by decide : ∀b:Bool,b=(Gates.acc b).testBit 14) _
  rw [p0 _ (by omega),goal,view,Gates.station,if_neg (by omega)]
  exact (by decide +kernel : ∀b:Bool,∀i:Fin 14,false=(Gates.acc b).testBit i.val) _ ⟨i,by omega⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
