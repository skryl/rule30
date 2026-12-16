import Rule30.PentaTollEastStrikeGridFifoSerialBand

/-! On every actual instance the alternating spacer is correct on
all but at most its first t cells after t raw ticks, even at its east
boundary. This replaces the nonreturning interior of the first code. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 720

theorem spacer {x : Row} {w : Word} (u : Word) (n : Nat) (e : w=u++Track.Z n)
    (g : Window.Slice x 0 (encode (Weave.input w))) :
    Band x (64+16*↑u.length) (64+16*↑u.length+16*↑n) := by
  rw [coded,e,packed,List.flatMap_append,Edge.many] at g
  let h := Frame.header 56 0 (Weave.input (u++Track.Z n)).head?
  have z : Window.Slice x (0+↑(h++u.flatMap block).length) (region n) := by
    apply Front.middle (u:=[true])
    rw [region,List.append_assoc,List.append_assoc,List.append_assoc]
    rw [List.append_assoc (u.flatMap block)] at g
    exact g
  rw [List.length_append,show h.length=64 from Frame.sizeHeader _ _ _,←packed,packedSize,
    show 0+↑(64+16*u.length:Nat)=(64+16*↑u.length:Int) by omega] at z
  exact interval z (by omega)

theorem keep {x : Row} {w : Word} (u : Word) (n : Nat) (e : w=u++Track.Z n)
    (g : Window.Slice x 0 (encode (Weave.input w))) (t : Nat) (j : Int)
    (l : 64+16*↑u.length+t≤j) (r : j≤64+16*↑u.length+16*↑n) :
    run x t j=x j := by
  have a := spacer u n e g
  exact (stable a (by omega) t _ l r).trans (a _ (by omega) r).symm

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem shield (f : Relay.Rule) (t : Nat) (j : Int)
    (l : 64+16*↑(Edge.source p s).length-603979744+t≤j)
    (r : j≤64+16*↑(Edge.source p s).length) :
    let x := Grid.seed f (patch (Edge.source p s))
    run x t j=x j := by
  obtain ⟨u,n,lx,e⟩ := Edge.terminal p s
  have d : Edge.source p s=(u++[true])++Track.Z (n+1) := by
    rw [e,List.append_assoc];rfl
  have a := congrArg List.length d
  rw [List.length_append,Track.Z_length] at a
  exact keep _ _ d (mounted p s f).data t j (by omega) (by omega)

theorem bulk (f : Relay.Rule) :
    let x := Grid.seed f (patch (Edge.source p s))
    let a := 64+16*(Edge.source p s).length-602406880
    ∀j : Nat,j<602406880 → run x 1572864 (a+j)=x (a+j) := by
  obtain ⟨u,n,l,e⟩ := Edge.terminal p s
  have h := congrArg List.length e
  rw [List.length_append,List.length_cons,Track.Z_length] at h
  dsimp only
  intro j b
  exact shield p s f _ _ (by omega) (by omega)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
