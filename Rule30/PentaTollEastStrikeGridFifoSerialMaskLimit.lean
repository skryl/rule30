import Rule30.PentaTollEastStrikeGridFifoSerialAppend

/-! Combine the forced displacement with the literal right edge.
The first conditional write cannot be placed anywhere within the
speed bound, at any positive time in the indicated interval. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 740

theorem firstPart {x : Row} {a : Int} {u v : Word} (h : Window.Slice x a (u++v)) :
    Window.Slice x a u := by
  intro i l
  rw [h i (by rw [List.length_append];omega),List.getElem_append_left l]

theorem full {x : Row} {a : Int} {u : Word} (e : (Weave.input u).head?=some true)
    (h : Window.Slice x a (compiler.step (encode (Weave.input u)))) :
    Window.Slice x (a+64) (pushed u++[true]) := by
  obtain ⟨r,v,l,g⟩ := push u e
  rw [g] at h
  have z : Window.Slice x (a+r.length) (pushed u++[true]) := by
    apply Front.middle (w:=r) (u:=v)
    rw [List.append_assoc r,List.append_assoc,List.singleton_append]
    rw [List.append_assoc r] at h
    exact h
  rw [l] at z
  exact z

theorem dark {x : Row} {u : Word} (h : Window.Tape x (encode (Weave.input u))) (t : Nat) :
    run x t (64+↑(packed u).length+2+t)=false := by
  have e := h.endBit.travel t
  rw [coded,List.length_append,Frame.sizeHeader,List.length_append,List.length_cons,
    List.length_cons,List.length_nil] at e
  rw [e _ (by omega),decide_eq_false (by omega)]

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem required {x : Row} {b : Int} {t : Nat}
    (h : Window.Tape x (encode (Weave.input (Edge.source p s))))
    (g : Window.Slice (run x t) b (pushed (Edge.source p s)))
    (bound : t≤301989864) (lo : 64-t≤b) (hi : b≤64+t) : b=64+t := by
  apply Edge.fullSpeed p s block ((blockSize true).trans (blockSize false).symm) different
    (written h.data) (firstPart g) _ lo hi
  rw [blockSize]
  omega

theorem noPair {x : Row} {b : Int} {t : Nat}
    (h : Window.Tape x (encode (Weave.input (Edge.source p s))))
    (bound : t≤301989864) (even : t%2=0) (lo : 64-t≤b) (hi : b≤64+t) :
    ¬Window.Slice (run x t) b (pushed (Edge.source p s)) := by
  intro g
  have e := required p s h g bound lo hi
  subst b
  have a := Edge.suffixBits g 0 (by decide)
  rw [show (64:Int)+↑t+↑(0:Nat)+(packed (Edge.source p s)).length=
    64+(packed (Edge.source p s)).length+t by omega] at a
  have r := high h (t/2)
  rw [show 2*(t/2)=t by omega] at r
  rw [r] at a
  contradiction

theorem noMark {x : Row} {b : Int} {t : Nat}
    (h : Window.Tape x (encode (Weave.input (Edge.source p s))))
    (bound : t≤301989864) (lo : 64-t≤b) (hi : b≤64+t) :
    ¬Window.Slice (run x t) b (pushed (Edge.source p s)++[true]) := by
  intro g
  have e := required p s h (firstPart g) bound lo hi
  subst b
  have a := Edge.suffixBits g 0 (by decide)
  rw [pushed,List.length_append,List.length_cons,List.length_cons,List.length_nil,
    show (64:Int)+↑t+↑(0:Nat)+↑((packed (Edge.source p s)).length+(0+1+1):Nat)=
    64+(packed (Edge.source p s)).length+2+t by omega,dark h] at a
  contradiction

theorem nowhere (f : Relay.Rule) {b : Int} {t : Nat}
    (bound : t≤301989864) (lo : -↑t≤b) (hi : b≤↑t) :
    ¬Window.Slice (run (Grid.seed f (patch (Edge.source p s))) t) b
      (compiler.step (encode (Track.Fixed.input p s))) := by
  intro a
  exact noMark p s (t:=t) (b:=b+64) (mounted p s f) bound (by omega) (by omega)
    (full (begins p s) a)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
