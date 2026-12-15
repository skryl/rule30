import Rule30.CompassGrowthCounterRaceSoloResult

/-!
A local view suffices at every tick. Away from the station
the command has no effect. The moving probe is read only
when its ten-phase scan reaches zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo

def wants : Mode → Bool
  | .scan _ v => decide (v.val=0)
  | _ => false

theorem ignores (h : Head) (b c : Bool) (f : wants h.mode=false) :
    gait h b=gait h c := by
  cases h with
  | mk j m =>
    cases m <;> simp [gait,wants] at *
    simp [*]

theorem probe (h : Head) (z w : Row)
    (g : wants h.mode=true → z (site h.place)=w (site h.place)) : next h z=next h w := by
  unfold next
  cases f : wants h.mode
  · exact ignores _ _ _ f
  rw [g f]

theorem given (q : Chase.Action) (h : Head) (z w : Row)
    (g : wants h.mode=true → z (site h.place)=w (site h.place)) :
    next (command q h) z=next (command q h) w := by
  cases q with
  | none | start => exact probe _ _ _ g
  | credit =>
    rw [command,arm]
    split
    · rfl
    exact probe _ _ _ g
  | reset =>
    rw [command,clear]
    split
    · rfl
    exact probe _ _ _ g

theorem locality {p : Nat} (c : Watch p) (z w : Row)
    (f : Chase.taps z=Chase.taps w)
    (g : wants c.head.mode=true → z (site c.head.place)=w (site c.head.place)) :
    tick c z=tick c w := by
  simp only [tick,issue,f]
  split
  · rw [given _ _ z w g]
  rw [probe _ z w g]

theorem launchBit {p s m y : Nat} {r : Option (Fin 13)} {z : Row}
    (a : Pass p s m y r z) (h : 13≤y) :
    let w := run z (launch p m)
    (issue (p:=p) .upX 0 dock w).act=.credit ∧
    (issue (p:=p) .upX 0 dock (Growth.replace w 6 false)).act=.none := by
  have l := a.stage.roomFor (i:=m+12) (by omega)
  have f := a.stage.zero (i:=m+12) (by omega) (by omega)
  rw [decide_eq_true (by omega),show visit p (m+12)+1=launch p m by unfold launch visit;omega] at f
  simp [issue,Chase.route,Chase.taps,Growth.replace,f]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
