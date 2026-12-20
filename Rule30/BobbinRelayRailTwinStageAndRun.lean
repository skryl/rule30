import Rule30.BobbinRelayRailTwinStageAnd

/-!
The live AND and its single-site intervention both keep the same
program. The fourteen positive ticks include the AND and the adapter.
The forward and rear counts describe exact traces at that reference row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndGate
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def supply (k j : Nat) (s : Tape) := Turn.program k (Turn.supply j s)
def endPort (k j : Nat) := 48+2932*k+1254+3493*j

theorem boot (a p q v : Bool) (s : Tape) :
    Pair (steps (test a p q v s) 13) 48 (marker a) (rear (!v)) 0 0 ∧
    drop (steps (test a p q v s) 13) 48=s := by
  have e := trace_window a p q v s
  have g : At (test a p q v s) 48 (Stage.tail (!v)) := by
    have h : ∀ i<48,test a p q v s i=(wire a p q v).testBit i := by
      intro i hi;simpa only [Nat.zero_add] using e i hi
    apply (Profile.launch h _).trans
    cases a <;> cases p <;> cases q <;> cases v <;> decide +kernel
  have z : Live.fits 46 (wire a p q v) (before.reverse++marker a)=true := by
    cases a <;> cases p <;> cases q <;> cases v <;> decide +kernel
  obtain ⟨b,t⟩ := Live.split (Live.fits_ok e z)
  have f := b.extend (b:=Stage.tail (!v)) (by rw [reverse_cancel];exact g)
  have u := (At.take (a:=pulse.take 4) (b:=before.drop 4) b).1
  refine ⟨⟨⟨rfl,u,rfl,t⟩,f⟩,?_⟩
  change trace (steps (test a p q v s) 13) 48 13=before at b
  rw [Repeat.before,b,restored,Repeat.packed]

theorem route (a p q v : Bool) (k j : Nat) (s : Tape) :
    let y := test a p q v (supply k j s)
    Pair (steps y 13) (endPort k j) (Turn.lead a) Turn.endMark
      (Turn.front a k j) (Turn.back (!v) k j) ∧ drop (steps y 13) (endPort k j)=s := by
  obtain ⟨f,e⟩ := boot a p q v (supply k j s)
  have t := iterate (k:=k) (s:=Rec.concat Turn.enter 1254 (Turn.supply j s))
    (w:=record) (l:=2932) (p:=132) (q:=rate (!v))
    (fun hn r v => advance hn r v) (by omega) f e
  simp only [Nat.zero_add] at t
  obtain ⟨w,d⟩ := Stage.unpack t.2
  have g := Turn.move (by omega) t.1 w
  exact iterate (k:=j) (s:=s) (w:=Turn.after) (l:=3493) (p:=Turn.speed a) (q:=30)
    (fun hn t z => Turn.next hn t z) (by omega) g d

theorem run (a p q : Bool) (k j : Nat) (s : Tape) :
    let x := start a p q (supply k j s)
    Pair (steps x 14) (endPort k j) (Turn.lead a) Turn.endMark
      (Turn.front a k j) (Turn.back (!(p && q)) k j) ∧ drop (steps x 14) (endPort k j)=s := by
  have h := route a p q (p && q) k j s
  dsimp only at h
  rw [ordinary,←steps_add] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndGate
