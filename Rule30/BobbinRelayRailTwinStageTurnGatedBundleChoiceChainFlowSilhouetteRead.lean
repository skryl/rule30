import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouettePulses

/-! Use the same protocol over any field. The reader consumes the sign only at the credit low and the parameter of each subsequent path is fixed by the observed cells. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
open Two.Residue Flow.Silhouette
open Flow.Paths (Point tap)
open Tag.Return.Needle (stamp entry)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G i k j t m : Nat} {x : Row} {p u : Point}

def notice (f : Point → Bool) (G d a r k : Nat) (u : Point) :=
  ∃n, First (fun t => f (Dual.probe G d a r k t)) n ∧
    u=Flow.Paths.join (Dual.court G d a r k n) (Dual.pad d (f (Dual.flag G d a r k n)))

def listen (f : Point → Bool) (G d k j t m : Nat) (u : Point) :=
  let a := action d j
  let r := k%d
  let b := offset G d a r
  First (fun e => f (test G e)) k ∧
    (j≤G ∧ First (fun e => f (code G k e)) j) ∧
    chase G d a b k t=needle G d a b m ∧ notice f G d a r m u

def contact (f : Point → Bool) (G d : Nat) (p : Point) :=
  ∃ k j t m u b c y v z w,
    let r := k%d
    let a := action d j
    listen f G d k j t m u ∧
    guide G d r k c=beacon G d r b ∧
    Dual.signal G d u y=Dual.rack G d a r m v ∧
    Dual.lineUp G d a r m v z=main G d r b w ∧
    p=main G d r b w

theorem receipt (h : Dual.Room M G) (g : Live x M G i) :
    notice (model M G i) G M.d (line M i).a (i%M.d) i u ↔
    Dual.notify x G M.d (line M i).a (i%M.d) i u := by
  obtain ⟨l,b⟩ := checks h g
  have a := (Dual.raw h g).1
  have e (n : Nat) :
      First (fun t => model M G i (Dual.probe G M.d (line M i).a (i%M.d) i t)) n ↔
      n=Dual.count M i := earliest fun t v => (l t v).trans (a t v)
  simp only [notice,Dual.notify,e,earliest a,exists_eq_left,b]

theorem gate (h : Fits M G) (g : Live x M G i) :
    First (fun z => model M G i (test G z)) k ↔ k=i :=
  earliest fun _ l => (triggers h g l).trans (Charged.index h g l)

theorem commandAt (h : Fits M G) (g : Live x M G i) :
    j≤G ∧ First (fun z => model M G i (code G i z)) j ↔ j=opcode M i+1 := by
  rw [earliest (i:=opcode M i+1) (fun _ l => (issues h g l).trans (instruction h g l))]
  have := (bounded h i).2.1
  omega

theorem agree (h : Dual.Room M G) (g : Live x M G i) :
    listen (model M G i) G M.d k j t m u ↔ Dual.initial x G M.d k j t m u := by
  dsimp only [listen,Dual.initial]
  rw [gate h.1 g,found h.1 g]
  by_cases e : k=i
  · subst k
    rw [commandAt h.1 g,issued h.1 g]
    by_cases c : j=opcode M i+1
    · subst j
      rw [(order M i).1,hit (Charged.positive h.1) M.pos (bounded h.1 i).2.2]
      by_cases v : m=i
      · subst m
        rw [receipt h g]
      simp [v,Ne.symm v]
    simp [c]
  simp [e]

theorem sameContact (h : Dual.Room M G) (g : Live x M G i) :
    contact (model M G i) G M.d p ↔ Dual.cycle x G M.d p := by
  simp only [contact,Dual.cycle,agree h g]

theorem sameAlarm (h : Fits M G) (g : Live x M G i) :
    Frontier.ring (model M G i) G ↔ alarm x G := by
  simp only [Frontier.ring,alarm,gate h g,found h g,exists_eq_left,issues h g (z:=1) (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
