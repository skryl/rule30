import Rule30.WatchHeadGauge

/-! Every Boolean gate and both timing paths are checked for the
new marker. The last timing path needs a little extra retained width
in its final hops. No constraint is placed on the higher half-row. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

open Quad.Glider (Hops ticks)

def front (p : Nat) := Card.pace.field p >>> 225

set_option maxHeartbeats 1000000 in
theorem frontOK (c : Card) (p : Nat) :
    agree 8 (c.field p >>> (c.width-8)) (front p)=true := by
  have chk : ∀ i : Fin 9,∀ k : Fin 15,
      let a := catalog i
      agree 8 (a.field k.val >>> (a.width-8)) (front k.val)=true := by decide +kernel
  apply listed (fun a => agree 8 (a.field p >>> (a.width-8)) (front p)=true) _ c
  intro i
  have a := chk i ⟨p%15,by omega⟩
  dsimp only [front] at a
  rw [Card.samePhase _ (p:=p%15) (r:=p) (by omega),
    Card.samePhase _ (p:=p%15) (r:=p) (by omega)] at a
  exact a

theorem trim {x : Row} {j : Int} {p : Nat} {s : Tape}
    (d : Deck x j p s) : Has x (j-8) 8 (front p) := by
  have w := (s 0).widths
  have k : Has x (j-8) 8 ((s 0).field p >>> ((s 0).width-8)) := by
    intro i l
    rw [Nat.testBit_shiftRight,d.top _ (by omega)]
    congr 1
    omega
  exact k.replace (Nat.le_refl _) (frontOK _ _)

def guardRoute (i : Fin 9) (q : Bool) : Hops :=
  if i.val=8 ∧ q=true then
    [(3,3),(4,3),(3,3),(9,2),(4,3),(3,3),(10,2),(3,3),(6,2),(3,3),(7,2),
     (3,3),(3,3),(8,2),(7,2),(3,3),(5,2),(3,3),(4,2),(3,3),(4,3),(4,2),
     (3,3),(6,2),(3,3),(5,2),(3,3),(4,2),(3,3),(6,2),(3,3),(3,3),(10,2),
     (7,2)]
  else HeadChip.route i q

def block (c : Card) (q : Bool) :=
  join 1 8 (front (8+c.shift)) (join 1 c.width (c.field 8) (marker q))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4000 in
theorem noHit (i : Fin 9) (q : Bool) :
    let c := catalog i
    ticks (guardRoute i q)=c.duration q ∧
      verify c.width 0 (8+(c.width+5)) (block c q) (guardRoute i q)=true := by
  decide +revert +kernel

theorem exclude (c : Card) (q : Bool) {x : Row} {j : Int}
    (h : Has x j (8+(c.width+5)) (block c q)) :
    off x j c.width 0 (c.duration q) := by
  revert h
  apply listed (fun a => Has x j (8+(a.width+5)) (block a q) →
    off x j a.width 0 (a.duration q)) _ c
  intro i h
  have a := noHit i q
  rw [←a.1]
  exact verified h a.2

theorem cone {x : Row} {j : Int} {s : Tape} {q : Bool}
    (h : Live x j q s) :
    off x (j-↑(s 0).width-8) (s 0).width 0 ((s 0).duration q) := by
  apply exclude (s 0) q
  apply (trim h.2.tail).append
  rw [show j-↑(s 0).width-8+↑(8:Nat)=j-↑(s 0).width by omega]
  exact h.2.top.append (by rw [Int.sub_add_cancel];exact h.1)

end Rule30.HeadGauge
