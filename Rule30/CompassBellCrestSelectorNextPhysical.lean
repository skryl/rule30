import Rule30.CompassBellCrestSelectorNextCode

namespace Rule30.HiddenTile.Selector.Next
open Ruler (frame)

theorem written (a b c d : Bool) (w : List Bool) :
    Written (run (board true a b c d w) (arrival w+43))
      (↑(arrival w)+24) c d (action a b (pick w)) := by
  have p := (receive a b c d w).write
  rw [←run_add,show (↑(arrival w):Int)-19+43=↑(arrival w)+24 by omega] at p
  exact p

theorem value (a b c d : Bool) (w : List Bool) :
    run (board true a b c d w) (arrival w+44) (↑(arrival w)+25)=
      action c d (action a b (pick w)) := by
  have p := (receive a b c d w).answer
  rw [←run_add,show (↑(arrival w):Int)-19+44=↑(arrival w)+25 by omega] at p
  exact p

theorem redirect (a b c d : Bool) (w : List Bool) :
    run (toggle (run (board true a b c d w) (arrival w+43)) (↑(arrival w)+26))
      1 (↑(arrival w)+25)=action c d (!(action a b (pick w))) := by
  rw [show (↑(arrival w):Int)+25=↑(arrival w)+24+1 by omega,
    show (↑(arrival w):Int)+26=↑(arrival w)+24+2 by omega]
  exact (written _ _ _ _ _).reverse.test

theorem masked (a b c d : Bool) (w : List Bool) :
    run (toggle (run (board true a b c d w) (arrival w+43)) (↑(arrival w)+25))
      1 (↑(arrival w)+25)=action (!c) d (action a b (pick w)) := by
  rw [show (↑(arrival w):Int)+25=↑(arrival w)+24+1 by omega]
  exact (written _ _ _ _ _).mask.test

theorem control (a b c d : Bool) (w : List Bool) :
    run (board false a b c d w) (arrival w+43) (↑(arrival w)+26)=(a && b) := by
  have z : Waiting (board false a b c d w) 0 (phase w.length) (arrival w+43) := by
    intro t _
    have f := Difference.bottom (darkLine a b w t) (darkPair a b w t)
    have := offsetLine w
    rw [joinPoint,clock,show (t+Pace.offset (line w))%17=(phase w.length+t)%17 by omega] at f
    intro i hi
    rw [frozen _ _ _ _ _ _ _ _ (by omega)]
    exact f i hi
  have q := quiet (lower false a b c d w) z (chooser w)
  rw [frame,show (-17:Int)+↑(arrival w+43)=↑(arrival w)+26 by omega] at q
  exact q

theorem distinct (a b c d e f : Bool) (w : List Bool)
    (h : board true a b c d w=board true a b e f w) : c=e ∧ d=f := by
  have v := written a b c d w
  rw [h] at v
  have p := written a b e f w
  have r := v.2.1.symm.trans p.2.1
  have s := v.2.2.symm.trans p.2.2
  cases c <;> cases d <;> cases e <;> cases f <;> simp_all

end Rule30.HiddenTile.Selector.Next
