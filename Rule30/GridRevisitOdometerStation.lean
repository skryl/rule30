import Rule30.GridRevisitOdometerReceiver
import Rule30.HiddenFollowRefireStation

/-!
A report computed at site 0 is routed to a separately loaded register.
One raw cell is both input and target in the moving frame. The same
equation at one fixed tick holds in every case, even when the pulse
itself has not yet arrived. Forcing the value at site 0 on tick 155
proves which signal actually controls the register.
-/
namespace Rule30.Grid.Revisit.Meter.Receiver
open HiddenTile
open HiddenFollow.Loop.Refire (East)
open HiddenFollow.Loop.Refire.Station
open Ruler (frame)

variable {x : Row} {a b c h m u : Bool}

def update (h m u c d : Bool) := h ^^ (if m then !u else d && c)

theorem raw (w : Strip x (-549) 5 (pins h m u)) :
    x (-549)=h ∧ x (-548)=m ∧ x (-547)=u ∧ x (-546)=true ∧ x (-545)=false := by
  have q := (by decide : ∀h m u : Bool,
      (pins h m u).testBit 0=h ∧ (pins h m u).testBit 1=m ∧
      (pins h m u).testBit 2=u ∧ (pins h m u).testBit 3=true ∧
      (pins h m u).testBit 4=false) h m u
  exact ⟨(w 0 (by decide)).trans q.1,(w 1 (by decide)).trans q.2.1,
    (w 2 (by decide)).trans q.2.2.1,(w 3 (by decide)).trans q.2.2.2.1,
    (w 4 (by decide)).trans q.2.2.2.2⟩

theorem ordinary (v : East x (-544) (packet a b c)) (w : Strip x (-549) 5 (pins h m u)) :
    run x 155 0=(a || b) ∧
    run x 375 0=(run x 155 0 && c) ∧
    run x 507 (-42)=update h m u c (run x 155 0) := by
  have p := third v
  obtain ⟨f,g⟩ := station v
  refine ⟨f,g,?_⟩
  rw [f]
  rw [show (-549:Int)=(-544)-5 by decide] at w
  have z := phase49 (x:=x) (j:= -544) (e:=((a || b) && c)) h m u w p.1.1 p.2
  rw [frame,show (-544:Int)-5+↑(507:Nat) = -42 by decide] at z
  exact z

theorem override (v : East x (-544) (packet a b c)) (w : Strip x (-549) 5 (pins h m u))
    (d : Bool) :
    let y := Relay.put (run x 155) 0 d
    run y 220 0=(d && c) ∧ run y 352 (-42)=update h m u c d := by
  obtain ⟨q,g⟩ := causal v d
  refine ⟨q,?_⟩
  obtain ⟨f,z⟩ := table h m u
  rw [←f] at w
  have b := follow (j:= -544) (t:=155) w (fun k l => (third v).1.1 k (by omega))
  have e : Strip (Relay.put (run x 155) 0 d) ((-389:Int)-5) 5 (layer (low (key h m u)) 204) := by
    intro i l
    rw [Relay.put,if_neg (by omega)]
    have r := b i l
    rw [frame,show (-544:Int)-5+↑i+↑(155:Nat)= -389-5+↑i by omega] at r
    exact r
  exact (binary (t:=340) (c:=204) (n:=32) (e:=(d && c)) (key h m u) rfl e g.1.1 g.2).trans
    (z (d && c))

theorem control (v : East x (-544) (packet a b c)) (w : Strip x (-549) 5 (pins h m u)) :
    let y := Relay.put (run x 155) 0 (!run x 155 0)
    run y 352 (-42)≠run x 507 (-42) ↔ m=false ∧ c=true := by
  dsimp only
  rw [(override v w _).2,(ordinary v w).2.2]
  exact (by decide : ∀h m u c d : Bool,
    update h m u c (!d)≠update h m u c d ↔ m=false ∧ c=true) _ _ _ _ _

end Rule30.Grid.Revisit.Meter.Receiver
