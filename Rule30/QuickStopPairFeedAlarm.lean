import Rule30.QuickStopPairFeedPins

/-! The first accepted trial occurs on the empty source tape.
Site 3 reports once, 32 ticks later, even if one never reads the tape. -/
namespace Rule30.Quick.Stop.Free.Port.PairFeed

open Tandem (count due)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem path (a b : Bool) :
    seed a b%2^20=0xa5a8e ∧ clear (seed a b) (2*count a b)=true ∧
    choose (sample (raw (seed a b) (2*count a b)))=2 := by
  cases a <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem finish (a b : Bool) :
    First (issued (initial a b)) (2*count a b) ∧
    (∀ t<due a b,run (initial a b) t 3=idle t) ∧
    (∀ t,reports (initial a b) t ↔ t=due a b) ∧
    ∀ t,due a b≤t →
      ∃ j,j<34 ∧ run (initial a b) (t+j) 3≠run (initial a b) (t+j+11) 3 := by
  rw [initial]
  obtain ⟨v,e,y⟩ := path a b
  have p := Port.init v
  have h := east (seed a b) (27+11*(2*count a b))
  have f := p.positive h (by decide) e (by omega)
  have m := p.break_at f
  rw [arrival,choice,delay,p.prefix h (by decide) e (Nat.le_refl _),y,
    show 11*(2*count a b+2)+10=due a b by unfold due;omega] at m
  exact ⟨f,m⟩

theorem date (a b : Bool) : due a b=142+44*a.toNat+44*b.toNat := by
  cases a <;> cases b <;> decide

theorem halt (a b : Bool) {j : Nat} (l : j≤count a b) :
    reports (initial a b) (22*j+32) ↔ tape (run (initial a b) (22*j))=[] := by
  change _ ↔ tape (command a b j)=[]
  rw [(finish a b).2.2.1,(accept l).1,Tandem.due]
  omega

theorem sum (a b : Bool) :
    (run (initial a b) 44 36=(a && b) ∧ run (initial a b) 44 48=(a ^^ b)) ∧
    (run (initial a b) 88 21=(a && b) ∧ run (initial a b) 88 46=(a ^^ b)) ∧
    operand (command a b (count a b))=(if a ^^ b then 125 else 39) := by
  have l := (Tandem.bound a b).1
  change (Tandem.wires (command a b 2) 36=(a && b) ∧
    Tandem.wires (command a b 2) 48=(a ^^ b)) ∧
    (Tandem.wires (command a b 4) 21=(a && b) ∧
    Tandem.wires (command a b 4) 46=(a ^^ b)) ∧ _
  rw [snapshot a b (j:=2) (by omega),snapshot a b (j:=4) (by omega),
    snapshot a b (Nat.le_refl _),Tandem.wires_seed,Tandem.wires_seed,
    (east _ 27).read (by decide)]
  cases a <;> cases b <;> decide +kernel

theorem joint (a b : Bool) :
    (∀ j≤count a b,tape (run (initial a b) (22*j))=
      (iterateSource CTS.next (CTS.initial Triplet.program (input a b)) j).tape) ∧
    (∀ j<count a b,tape (command a b (j+1))=(tape (command a b j)).tail ++
      if append (command a b j) then Tandem.code else []) ∧
    (run (initial a b) 88 36=a ∧ run (initial a b) 88 34=b) ∧
    (∀ t<due a b,run (initial a b) t 3=idle t) ∧
    (∀ t,reports (initial a b) t ↔ t=due a b) ∧
    due a b=142+44*a.toNat+44*b.toNat := by
  have u := (pins a b).2.2.2.2
  exact ⟨fun _ => simulation,fun _ => update,⟨u.2,u.1⟩,(finish a b).2.1,
    (finish a b).2.2.1,date a b⟩

end Rule30.Quick.Stop.Free.Port.PairFeed
